(** Side-car ASPs: ASPs implemented inside the CVM and served by the
    dispatcher before the manifest is consulted.  Ids carry the reserved
    prefix "cvm:".  See docs/self_certification_plan.md.

    Spike scope: [cvm:hashfile] only. *)
From RocqCandy Require Import All.
From RocqJSON Require Import JSON.
From CoplandSpec Require Import Term_Defs Attestation_Session.
From CVM Require Import Sidecar_Axioms.

Local Open Scope string_scope.

Definition SIDECAR_PREFIX : string := "cvm:".

Definition SIDECAR_HASHFILE : ASP_ID := "cvm:hashfile".
Definition SIDECAR_ARG_FILEPATH : string := "filepath".

(** True iff [a] is reserved for a side-car ASP. *)
Definition is_sidecar_asp (a : ASP_ID) : bool :=
  String.prefix SIDECAR_PREFIX a.

Definition sidecar_runtime {A} (r : Result A string) : Result A DispatcherErrors :=
  match r with
  | res a => res a
  | err m => err (Runtime ("sidecar: " ++ m))
  end.

(** Serve a side-car ASP.  Returns only the ASP's own RawEv, as an external
    ASP would over stdout; [bundle_asp] applies the EXTEND/REPLACE typing. *)
Definition sidecar_dispatch (par : ASP_PARAMS) (rawEv : RawEv)
    : Result RawEv DispatcherErrors :=
  let '(asp_paramsC aspid args) := par in
  if dec_eq aspid SIDECAR_HASHFILE then
    path <- sidecar_runtime (JSON_get_string SIDECAR_ARG_FILEPATH args) ;;
    digest <- sidecar_runtime (sidecar_sha256_file path) ;;
    res [digest]
  else err Unavailable.

Local Close Scope string_scope.
