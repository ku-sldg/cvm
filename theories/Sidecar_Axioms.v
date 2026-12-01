(** Primitives for the CVM's side-car ASPs (inline ASPs served by the CVM
    itself, see docs/self_certification_plan.md).

    Like the IO stubs in IO_Axioms.v these are Admitted here and realised
    in stubs/Sidecar_Axioms.cml.  They sit below the verification boundary:
    the dispatcher that calls them is the abstract [asp_cb] of
    [Session_Config], which no proof unfolds. *)
From RocqCandy Require Import All.
From CoplandSpec Require Import Term_Defs System_Types.

(** sha256 of the file at an absolute path, as a base64 BS (the asp-libs
    RawEv convention, so it compares equal with [hashfile] output). *)
Definition sidecar_sha256_file (path : FS_Location) : Result BS string. Admitted.
