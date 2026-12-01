(** Side-car ASPs: ASPs implemented inside the CVM and served by the
    dispatcher before the manifest is consulted.  Ids carry the reserved
    prefix "cvm:".  See docs/self_certification_plan.md.

    Phase 2 scope: the five side-car ASPs, the canonical JSON form used by
    [cvm:input], the built-in GlobalContext fragment that types them, and
    the conflict check applied to every incoming session. *)
From RocqCandy Require Import All.
From RocqJSON Require Import JSON.
From CoplandSpec Require Import Term_Defs Attestation_Session Interface.Interface.
From CoplandManifestTools Require Import Manifest.
From CVM Require Import Sidecar_Axioms.

Local Open Scope string_scope.
Local Open Scope map_scope.

(** The release this binary certifies as.  Keep in step with meta.yml. *)
Definition CVM_VERSION : string := "0.6.0".

Definition SIDECAR_PREFIX : string := "cvm:".

Definition SIDECAR_HASHFILE  : ASP_ID := "cvm:hashfile".
Definition SIDECAR_HASHBYTES : ASP_ID := "cvm:hashbytes".
Definition SIDECAR_INPUT     : ASP_ID := "cvm:input".
Definition SIDECAR_SELF      : ASP_ID := "cvm:self".
Definition SIDECAR_VERSION   : ASP_ID := "cvm:version".

Definition SIDECAR_ARG_FILEPATH : string := "filepath".
Definition SIDECAR_ARG_INPUT    : string := "input".
Definition SIDECAR_INPUT_MANIFEST : string := "manifest".
Definition SIDECAR_INPUT_SESSION  : string := "session".
Definition SIDECAR_INPUT_TERM     : string := "term".

(** The appraisal dual of every side-car ASP: a golden comparison. *)
Definition SIDECAR_APPR_DUAL : ASP_ID := "goldenbytes_appr".

(** True iff [a] is reserved for a side-car ASP. *)
Definition is_sidecar_asp (a : ASP_ID) : bool :=
  String.prefix SIDECAR_PREFIX a.

Definition sidecar_runtime {A} (r : Result A string) : Result A DispatcherErrors :=
  match r with
  | res a => res a
  | err m => err (Runtime ("sidecar: " ++ m))
  end.

(** * Canonical JSON

    [cvm:input] digests the CVM's own printing of a parsed input.  Object
    keys are sorted (codepoint order) at every level so that two inputs
    differing only in key order digest alike.  Arrays keep their order:
    for a manifest's [asps] or a RawEv it is significant. *)

Fixpoint insert_kv (p : string * JSON) (l : list (string * JSON))
    : list (string * JSON) :=
  match l with
  | [] => [p]
  | q :: rest =>
      if sidecar_string_ltb (fst p) (fst q)
      then p :: q :: rest
      else q :: insert_kv p rest
  end.

Fixpoint sort_kv (l : list (string * JSON)) : list (string * JSON) :=
  match l with
  | [] => []
  | p :: rest => insert_kv p (sort_kv rest)
  end.

Fixpoint canonical_json (j : JSON) : JSON :=
  match j with
  | JSON_Object m =>
      let fix go (m : list (string * JSON)) : list (string * JSON) :=
        match m with
        | [] => []
        | (k, v) :: rest => (k, canonical_json v) :: go rest
        end
      in JSON_Object (sort_kv (go m))
  | JSON_Array l =>
      let fix go (l : list JSON) : list JSON :=
        match l with
        | [] => []
        | x :: rest => canonical_json x :: go rest
        end
      in JSON_Array (go l)
  | _ => j
  end.

(** The serialisation [cvm:input] hashes: the CVM's JSON printer over the
    canonical form of the parsed structure. *)
Definition sidecar_input_json (am : Manifest) (ats : Attestation_Session)
    (t : Term) (which : string) : Result JSON string :=
  if dec_eq which SIDECAR_INPUT_MANIFEST then res (to_JSON am)
  else if dec_eq which SIDECAR_INPUT_SESSION then res (to_JSON ats)
  else if dec_eq which SIDECAR_INPUT_TERM then res (to_JSON t)
  else err ("cvm:input: unknown input '" ++ which
            ++ "' (expected manifest, session or term)").

Definition sidecar_input_digest (am : Manifest) (ats : Attestation_Session)
    (t : Term) (which : string) : Result BS string :=
  js <- sidecar_input_json am ats t which ;;
  res (sidecar_sha256_string (to_string (canonical_json js))).

(** * Dispatch

    Serves a side-car ASP.  Returns only the ASP's own RawEv, as an external
    ASP would over stdout; [bundle_asp] applies the EXTEND typing.
    [am], [ats] and [t] are the inputs the CVM parsed for this request. *)
Definition sidecar_dispatch (am : Manifest) (ats : Attestation_Session) (t : Term)
    (par : ASP_PARAMS) (rawEv : RawEv) : Result RawEv DispatcherErrors :=
  let '(asp_paramsC aspid args) := par in
  if dec_eq aspid SIDECAR_HASHFILE then
    path <- sidecar_runtime (JSON_get_string SIDECAR_ARG_FILEPATH args) ;;
    digest <- sidecar_runtime (sidecar_sha256_file path) ;;
    res [digest]
  else if dec_eq aspid SIDECAR_HASHBYTES then
    digest <- sidecar_runtime (sidecar_sha256_rawev rawEv) ;;
    res [digest]
  else if dec_eq aspid SIDECAR_INPUT then
    which <- sidecar_runtime (JSON_get_string SIDECAR_ARG_INPUT args) ;;
    digest <- sidecar_runtime (sidecar_input_digest am ats t which) ;;
    res [digest]
  else if dec_eq aspid SIDECAR_SELF then
    digest <- sidecar_runtime (sidecar_sha256_self tt) ;;
    res [digest]
  else if dec_eq aspid SIDECAR_VERSION then
    res [sidecar_b64_encode CVM_VERSION]
  else err Unavailable.

(** * Built-in typing

    Every side-car ASP is EXTEND 1: it prepends one digest and never
    consumes evidence, except [cvm:hashbytes], which reads all of it. *)
Definition sidecar_pos_one : pos_nat := exist _ 1 Nat.lt_0_1.

Definition sidecar_extend (i : EvIn) : EvSig :=
  ev_arrow (EXTEND sidecar_pos_one i) [].

Definition sidecar_asp_types : ASP_Type_Env :=
  [ (SIDECAR_HASHFILE,  sidecar_extend InNone) ;
    (SIDECAR_HASHBYTES, sidecar_extend InAll) ;
    (SIDECAR_INPUT,     sidecar_extend InNone) ;
    (SIDECAR_SELF,      sidecar_extend InNone) ;
    (SIDECAR_VERSION,   sidecar_extend InNone) ].

Definition sidecar_asp_comps : ASP_Compat_MapT :=
  map (fun '(k, _) => (k, SIDECAR_APPR_DUAL)) sidecar_asp_types.

Definition strip_sidecar {B : Type} (m : Map ASP_ID B) : Map ASP_ID B :=
  filter (fun '(k, _) => negb (is_sidecar_asp k)) m.

(** The session context the CVM actually runs with: the built-in fragment
    first (so lookups find it), then the caller's entries for all other
    ids. *)
Definition merge_sidecar_context (G : GlobalContext) : GlobalContext :=
  {| asp_types := List.app sidecar_asp_types (strip_sidecar (asp_types G)) ;
     asp_comps := List.app sidecar_asp_comps (strip_sidecar (asp_comps G)) |}.

(** * Conflict check

    A caller may repeat a built-in entry verbatim (a session generator that
    types everything it uses) but may not retype a side-car ASP, give it a
    different dual, or type a side-car id this release does not serve.
    Any of those rejects the request before anything runs. *)
Fixpoint check_sidecar_types (l : Map ASP_ID EvSig) : Result unit string :=
  match l with
  | [] => res tt
  | (k, v) :: rest =>
      if is_sidecar_asp k then
        match sidecar_asp_types ![ k ] with
        | None => err ("session types unknown side-car ASP '" ++ k ++ "'")
        | Some v' =>
            if dec_eq (to_JSON v) (to_JSON v')
            then check_sidecar_types rest
            else err ("session retypes side-car ASP '" ++ k
                      ++ "'; its type is fixed by the CVM release")
        end
      else check_sidecar_types rest
  end.

Fixpoint check_sidecar_comps (l : Map ASP_ID ASP_ID) : Result unit string :=
  match l with
  | [] => res tt
  | (k, v) :: rest =>
      if is_sidecar_asp k then
        match sidecar_asp_comps ![ k ] with
        | None => err ("session gives a dual for unknown side-car ASP '" ++ k ++ "'")
        | Some v' =>
            if dec_eq v v'
            then check_sidecar_comps rest
            else err ("session changes the appraisal dual of side-car ASP '" ++ k
                      ++ "' to '" ++ v ++ "'; it is fixed to '" ++ v' ++ "'")
        end
      else check_sidecar_comps rest
  end.

Definition check_sidecar_context (G : GlobalContext) : Result unit string :=
  _ <- check_sidecar_types (asp_types G) ;;
  check_sidecar_comps (asp_comps G).

Local Close Scope map_scope.
Local Close Scope string_scope.
