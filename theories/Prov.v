(** The prov:* ids, served by the CVM itself (docs/prov_design.md): the
    dispatcher answers them before the manifest is consulted. *)
From RocqCandy Require Import All.
From RocqJSON Require Import JSON.
From CoplandSpec Require Import Term_Defs Attestation_Session Interface.Interface
  Built_In_Params JSON_Canonical.
From CoplandManifestTools Require Import Manifest.
From CVM Require Import IO_Utils.

Local Open Scope string_scope.
Local Open Scope map_scope.

(** The release this binary reports as prov:version.  Keep in step with meta.yml. *)
Definition CVM_VERSION : string := "0.6.0".

Definition PROV_PREFIX : string := "prov:".

(* Reserved for the CVM: a manifest cannot shadow one. *)
Definition is_prov_asp (a : ASP_ID) : bool := String.prefix PROV_PREFIX a.

Definition prov_runtime {A} (r : Result A string) : Result A DispatcherErrors :=
  match r with
  | res a => res a
  | err m => err (Runtime ("prov: " ++ m))
  end.

(** * Startup values: fixed for the run, taken before any ASP executes. *)
Record Prov_Static := mkProvStatic {
  ps_self     : BS ;
  ps_version  : BS ;
  ps_manifest : BS ;
  ps_session  : BS ;
  ps_term     : BS ;
  ps_evidence : BS ;
}.

(* The CVM's own printing of a parsed input, keys sorted (JSON_Canonical.v):
   the bytes the input digests are over, and what [cvm --canonical] prints. *)
Definition canonical_string {A} `{Jsonifiable A} (x : A) : string :=
  to_string (JSON_canonicalize (to_JSON x)).

Definition canonical_digest {A} `{Jsonifiable A} (x : A) : BS :=
  digest_string (canonical_string x).

(* [t] and [e] are the request's term and evidence as written, before elaboration. *)
Definition compute_prov_static (am : Manifest) (ats : Attestation_Session)
    (t : Term) (e : Evidence) : Result Prov_Static string :=
  self <- digest_self tt ;;
  res (mkProvStatic self (b64_encode_string CVM_VERSION)
        (canonical_digest am) (canonical_digest ats)
        (canonical_digest t) (canonical_digest e)).

Definition prov_input_digest (ps : Prov_Static) (which : string) : Result BS string :=
  if dec_eq which prov_input_manifest then res (ps_manifest ps)
  else if dec_eq which prov_input_session then res (ps_session ps)
  else if dec_eq which prov_input_term then res (ps_term ps)
  else if dec_eq which prov_input_evidence then res (ps_evidence ps)
  else err ("prov:input: unknown input '" ++ which ++ "'").

(** * Resolution shared with the dispatcher: the binary measured is the binary executed. *)
Definition resolve_asp_location (am : Manifest) (aspBin : FS_Location)
    (aspid : ASP_ID) : FS_Location :=
  let rel := match (ASP_Mapping am) ![ aspid ] with
             | Some loc => loc
             | None => aspid_to_fs_location aspid
             end in
  fs_location_join aspBin rel.

(* The target must be in the manifest, exactly as its own dispatch requires (decision 8). *)
Definition prov_asp_digest (am : Manifest) (aspBin : FS_Location) (args : ASP_ARGS)
    : Result BS DispatcherErrors :=
  target <- prov_runtime (JSON_get_string prov_asp_key args) ;;
  if in_dec_set target (asps am)
  then prov_runtime (digest_fs_location (resolve_asp_location am aspBin target))
  else err Unavailable.

(** Serves a prov:* id.  Returns the ASP's own RawEv, as an external ASP would
    over stdout; [bundle_asp] applies the EXTEND typing. *)
Definition prov_dispatch (am : Manifest) (aspBin : FS_Location) (ps : Prov_Static)
    (par : ASP_PARAMS) : Result RawEv DispatcherErrors :=
  let '(asp_paramsC aspid args) := par in
  if dec_eq aspid prov_self_aspid then res [ps_self ps]
  else if dec_eq aspid prov_version_aspid then res [ps_version ps]
  else if dec_eq aspid prov_input_aspid then
    which <- prov_runtime (JSON_get_string prov_input_key args) ;;
    d <- prov_runtime (prov_input_digest ps which) ;;
    res [d]
  else if dec_eq aspid prov_asp_aspid then
    d <- prov_asp_digest am aspBin args ;;
    res [d]
  else err Unavailable.

(** * The context the CVM runs with.  The caller writes the context, but the
    prov:* entries are the CVM's: it supplies them, accepts a caller's copy
    only verbatim, and refuses a different entry or an id this release does
    not serve (the input:session digest is over the session as written, so a
    silent substitution would misdescribe the run).  Idempotent, since the
    merged session is forwarded to bpar subprocesses and remote places. *)
Fixpoint merge_prov_map {B : Type} (eqb : B -> B -> bool) (what : string)
    (builtin : Map ASP_ID B) (l : Map ASP_ID B) : Result (Map ASP_ID B) string :=
  match l with
  | [] => res []
  | (k, v) :: rest =>
      if is_prov_asp k then
        match builtin ![ k ] with
        | None => err ("session names unknown prov id '" ++ k ++ "'")
        | Some v' =>
            if eqb v v' then merge_prov_map eqb what builtin rest
            else err ("session " ++ what ++ " for '" ++ k ++ "' is fixed by the CVM release")
        end
      else (m <- merge_prov_map eqb what builtin rest ;; res ((k, v) :: m))
  end.

Definition same_type (a b : EvSig) : bool := if dec_eq (to_JSON a) (to_JSON b) then true else false.
Definition same_dual (a b : ASP_ID) : bool := if dec_eq a b then true else false.

Definition merge_prov_context (G : GlobalContext) : Result GlobalContext string :=
  types <- merge_prov_map same_type "type" prov_builtin_types (asp_types G) ;;
  comps <- merge_prov_map same_dual "appraisal dual" prov_builtin_comps (asp_comps G) ;;
  res {| asp_types := List.app prov_builtin_types types ;
         asp_comps := List.app prov_builtin_comps comps |}.

(** * Facts about the merge. *)
Definition non_prov_entry {B : Type} (kv : ASP_ID * B) : bool := negb (is_prov_asp (fst kv)).

(* A caller's prov:* entry is a verbatim copy of the built-in. *)
Definition matches_builtin {B : Type} (same : B -> B -> bool) (builtin : Map ASP_ID B)
    (kv : ASP_ID * B) : Prop :=
  is_prov_asp (fst kv) = true ->
  exists v', builtin ![ fst kv ] = Some v' /\ same (snd kv) v' = true.

(* On success the result is the caller's non-prov entries, in order, and every
   prov:* entry the caller wrote matched the built-in; otherwise it fails. *)
Lemma merge_prov_map_spec : forall {B : Type} same what (builtin l m : Map ASP_ID B),
  merge_prov_map same what builtin l = res m <->
  (m = filter non_prov_entry l /\ Forall (matches_builtin same builtin) l).
Proof.
  induction l as [| [k v] rest IH]; intros m; simpl.
  - split.
    + intros H; inversion H; subst; split > [ reflexivity | constructor ].
    + intros [H _]; subst; reflexivity.
  - unfold non_prov_entry at 1; unfold matches_builtin at 1; simpl.
    destruct (is_prov_asp k) eqn:Hp; simpl.
    + destruct (builtin ![ k ]) as [v'|] eqn:Hl.
      * destruct (same v v') eqn:He.
        -- rewrite IH; split.
           ++ intros [Hm HF]; split > [ assumption | constructor > [ intros _; exists v'; simpl; split > [ exact Hl | exact He ] | assumption ] ].
           ++ intros [Hm HF]; inversion HF; subst; split > [ reflexivity | assumption ].
        -- split.
           ++ intros H; inversion H.
           ++ intros [_ HF]; inversion HF as [| ? ? Hhd _]; subst.
              destruct (Hhd Hp) as [v'' [Hl' He']]; simpl in *; rewrite Hl in Hl'; inversion Hl'; subst; congruence.
      * split.
        -- intros H; inversion H.
        -- intros [_ HF]; inversion HF as [| ? ? Hhd _]; subst.
           destruct (Hhd Hp) as [v'' [Hl' _]]; simpl in *; congruence.
    + destruct (merge_prov_map same what builtin rest) as [m'|e].
      * destruct (proj1 (IH m') eq_refl) as [Hm' HF']; subst; split.
        -- intros H; inversion H; subst; split > [ reflexivity | constructor > [ intros Hc; simpl in Hc; congruence | assumption ] ].
        -- intros [Hm _]; subst; reflexivity.
      * split.
        -- intros H; inversion H.
        -- intros [Hm HF]; inversion HF as [| ? ? _ HF']; subst.
           pose proof (proj2 (IH _) (conj eq_refl HF')) as Hbad; inversion Hbad.
Qed.

Lemma prov_builtin_entry : forall {B : Type} (v0 : B) kv,
  In kv (map (fun aid => (aid, v0)) prov_aspids) -> snd kv = v0 /\ is_prov_asp (fst kv) = true.
Proof.
  intros B v0 kv Hin; apply in_map_iff in Hin; destruct Hin as [aid [Hkv Haid]]; subst; simpl.
  split > [ reflexivity | ].
  simpl in Haid; repeat (destruct Haid as [Haid | Haid]; try (subst; reflexivity)); destruct Haid.
Qed.

Lemma prov_builtin_types_entry : forall kv,
  In kv prov_builtin_types -> snd kv = prov_evsig /\ is_prov_asp (fst kv) = true.
Proof. apply prov_builtin_entry. Qed.

Lemma prov_builtin_comps_entry : forall kv,
  In kv prov_builtin_comps -> snd kv = prov_appr_aspid /\ is_prov_asp (fst kv) = true.
Proof. apply prov_builtin_entry. Qed.

Lemma same_type_eq : forall a b, same_type a b = true -> to_JSON a = to_JSON b.
Proof. intros a b H; unfold same_type in H; destruct (dec_eq (to_JSON a) (to_JSON b)) > [ assumption | inversion H ]. Qed.
Lemma same_type_refl : forall a, same_type a a = true.
Proof. intros a; unfold same_type; destruct (dec_eq (to_JSON a) (to_JSON a)) > [ reflexivity | congruence ]. Qed.
Lemma same_dual_eq : forall a b, same_dual a b = true -> a = b.
Proof. intros a b H; unfold same_dual in H; destruct (dec_eq a b) > [ assumption | inversion H ]. Qed.
Lemma same_dual_refl : forall a, same_dual a a = true.
Proof. intros a; unfold same_dual; destruct (dec_eq a a) > [ reflexivity | congruence ]. Qed.

(* Keep simpl from unrolling the concrete fragment inside the proofs below. *)
Opaque prov_builtin_types prov_builtin_comps same_type same_dual.

(* No silent substitution: a prov:* entry the caller wrote is the one the run uses. *)
Theorem merge_prov_context_keeps_types : forall G G' k v,
  merge_prov_context G = res G' ->
  In (k, v) (asp_types G) -> is_prov_asp k = true ->
  exists v', (asp_types G') ![ k ] = Some v' /\ to_JSON v = to_JSON v'.
Proof.
  intros G G' k v H Hin Hp; unfold merge_prov_context in H.
  destruct (merge_prov_map _ _ prov_builtin_types (asp_types G)) as [types|] eqn:Ht > [ | inversion H ].
  destruct (merge_prov_map _ _ prov_builtin_comps (asp_comps G)) as [comps|] eqn:Hc > [ | inversion H ].
  inversion H; subst; clear H; simpl.
  apply merge_prov_map_spec in Ht; destruct Ht as [_ HF].
  rewrite Forall_forall in HF; destruct (HF _ Hin Hp) as [v' [Hl He]]; simpl in Hl, He.
  exists v'; rewrite lookup_app, Hl; split > [ reflexivity | exact (same_type_eq _ _ He) ].
Qed.

Theorem merge_prov_context_keeps_comps : forall G G' k v,
  merge_prov_context G = res G' ->
  In (k, v) (asp_comps G) -> is_prov_asp k = true ->
  (asp_comps G') ![ k ] = Some v.
Proof.
  intros G G' k v H Hin Hp; unfold merge_prov_context in H.
  destruct (merge_prov_map _ _ prov_builtin_types (asp_types G)) as [types|] eqn:Ht > [ | inversion H ].
  destruct (merge_prov_map _ _ prov_builtin_comps (asp_comps G)) as [comps|] eqn:Hc > [ | inversion H ].
  inversion H; subst; clear H; simpl.
  apply merge_prov_map_spec in Hc; destruct Hc as [_ HF].
  rewrite Forall_forall in HF; destruct (HF _ Hin Hp) as [v' [Hl He]]; simpl in Hl, He.
  rewrite lookup_app, Hl, (same_dual_eq _ _ He); reflexivity.
Qed.

(* Idempotence: the merged session is what bpar subprocesses and remote places
   receive, and merging it again changes nothing. *)
Lemma lookup_uniform : forall {B : Type} (l : Map ASP_ID B) v0 k v,
  (forall kv, In kv l -> snd kv = v0) -> In (k, v) l -> l ![ k ] = Some v0.
Proof.
  induction l as [| [k' v'] rest IH]; intros v0 k v Hu Hin; simpl in *.
  - destruct Hin.
  - destruct (dec_eq k k').
    + f_equal; apply (Hu (k', v')); left; reflexivity.
    + destruct Hin as [Hin | Hin].
      * inversion Hin; subst; congruence.
      * eapply IH > [ intros kv Hkv; apply Hu; right; exact Hkv | exact Hin ].
Qed.

Lemma filter_all_false : forall {A : Type} (f : A -> bool) l,
  (forall x, In x l -> f x = false) -> filter f l = [].
Proof.
  induction l as [| x rest IH]; intros H; simpl.
  - reflexivity.
  - rewrite (H x (or_introl eq_refl)); apply IH; intros y Hy; apply H; right; exact Hy.
Qed.

Lemma filter_all_true : forall {A : Type} (f : A -> bool) l,
  (forall x, In x l -> f x = true) -> filter f l = l.
Proof.
  induction l as [| x rest IH]; intros H; simpl.
  - reflexivity.
  - rewrite (H x (or_introl eq_refl)); f_equal; apply IH; intros y Hy; apply H; right; exact Hy.
Qed.

Lemma merge_prov_map_again : forall {B : Type} (same : B -> B -> bool) (what : string)
    (builtin kept : Map ASP_ID B) (v0 : B),
  (forall a, same a a = true) ->
  (forall kv, In kv builtin -> snd kv = v0 /\ is_prov_asp (fst kv) = true) ->
  (forall kv, In kv kept -> is_prov_asp (fst kv) = false) ->
  merge_prov_map same what builtin (List.app builtin kept) = res kept.
Proof.
  intros B same what builtin kept v0 Hrefl Hb Hk.
  apply merge_prov_map_spec; split.
  - assert (Hfb : filter non_prov_entry builtin = []).
    { apply filter_all_false; intros x Hx; unfold non_prov_entry; rewrite (proj2 (Hb x Hx)); reflexivity. }
    assert (Hfk : filter non_prov_entry kept = kept).
    { apply filter_all_true; intros x Hx; unfold non_prov_entry; rewrite (Hk x Hx); reflexivity. }
    rewrite filter_app, Hfb, Hfk; reflexivity.
  - apply Forall_app; split; rewrite Forall_forall; intros [k v] Hin Hp; simpl in *.
    + destruct (Hb _ Hin) as [Hv _]; simpl in Hv; subst.
      exists v0; split > [ eapply lookup_uniform > [ intros kv Hkv; exact (proj1 (Hb kv Hkv)) | exact Hin ] | apply Hrefl ].
    + pose proof (Hk _ Hin) as Hf; simpl in Hf; congruence.
Qed.

Lemma kept_non_prov : forall {B : Type} (l : Map ASP_ID B) kv,
  In kv (filter non_prov_entry l) -> is_prov_asp (fst kv) = false.
Proof.
  intros B l kv Hkv; apply filter_In in Hkv; destruct Hkv as [_ Hkv]; unfold non_prov_entry in Hkv.
  destruct (is_prov_asp (fst kv)) > [ inversion Hkv | reflexivity ].
Qed.

Theorem merge_prov_context_idem : forall G G',
  merge_prov_context G = res G' -> merge_prov_context G' = res G'.
Proof.
  intros G G' H; unfold merge_prov_context in *.
  destruct (merge_prov_map _ _ prov_builtin_types (asp_types G)) as [types|] eqn:Ht > [ | inversion H ].
  destruct (merge_prov_map _ _ prov_builtin_comps (asp_comps G)) as [comps|] eqn:Hc > [ | inversion H ].
  inversion H; subst; clear H; simpl.
  apply merge_prov_map_spec in Ht; destruct Ht as [Ht _]; subst.
  apply merge_prov_map_spec in Hc; destruct Hc as [Hc _]; subst.
  rewrite (merge_prov_map_again _ _ _ _ prov_evsig)
    > [ | exact same_type_refl | apply prov_builtin_types_entry | apply kept_non_prov ].
  rewrite (merge_prov_map_again _ _ _ _ prov_appr_aspid)
    > [ | exact same_dual_refl | apply prov_builtin_comps_entry | apply kept_non_prov ].
  reflexivity.
Qed.

Transparent prov_builtin_types prov_builtin_comps same_type same_dual.

Local Close Scope map_scope.
Local Close Scope string_scope.
