(** Primitives for the CVM's side-car ASPs (inline ASPs served by the CVM
    itself, see docs/self_certification_plan.md).

    Like the IO stubs in IO_Axioms.v these are Admitted here and realised
    in stubs/Sidecar_Axioms.cml.  They sit below the verification boundary:
    the dispatcher that calls them is the abstract [asp_cb] of
    [Session_Config], which no proof unfolds.

    Every digest is returned as a base64 BS (the asp-libs RawEv convention),
    so side-car slots compare equal with [hashfile]/[hashevidence] output
    under [goldenbytes_appr]. *)
From RocqCandy Require Import All.
From CoplandSpec Require Import Term_Defs System_Types.

(** sha256 of the file at an absolute path. *)
Definition sidecar_sha256_file (path : FS_Location) : Result BS string. Admitted.

(** sha256 of the bytes of a string (used for the CVM's own serialisation of
    its inputs). *)
Definition sidecar_sha256_string (s : string) : BS. Admitted.

(** sha256 over a RawEv: each entry base64-decoded, the decoded bytes
    concatenated in order — the semantics of the asp-libs [hashevidence]. *)
Definition sidecar_sha256_rawev (r : RawEv) : Result BS string. Admitted.

(** sha256 of the running executable, located through the OS.  Takes unit so
    the extracted value is a function, not a startup-time computation. *)
Definition sidecar_sha256_self (u : unit) : Result BS string. Admitted.

(** base64 of the bytes of a string. *)
Definition sidecar_b64_encode (s : string) : BS. Admitted.

(** Codepoint-order string comparison, used to sort object keys when
    canonicalising JSON.  (Stdlib string comparison does not extract to
    CakeML native strings.) *)
Definition sidecar_string_ltb (a b : string) : bool. Admitted.
