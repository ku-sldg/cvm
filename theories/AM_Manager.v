From RocqCandy Require Import All.
From RocqJSON Require Import JSON.
From CoplandSpec Require Import System_Types.
From CoplandManifestTools Require Import Manifest.
From RocqLogging Require Import Logging.

Local Open Scope string_scope.

Global Instance Stringifiable_LogLevel : Stringifiable LogLevel := {
  to_string l := 
    match l with
    | Debug => "Debug"
    | Info => "Info"
    | Warning => "Warning"
    | Error => "Error"
    | Critical => "Critical"
    end;
  from_string s :=
    match s with
    | "Debug" => res Debug
    | "Info" => res Info
    | "Warning" => res Warning
    | "Error" => res Error
    | "Critical" => res Critical
    | _ => err ("Invalid LogLevel string: '" ++ s ++ "', valid values are [ 'Debug', 'Info', 'Warning', 'Error', 'Critical' ].")
    end;
  canonical_stringification s := 
      match s with 
      | Debug => eq_refl
      | Info => eq_refl
      | Warning => eq_refl
      | Error => eq_refl
      | Critical => eq_refl
      end
}.

Local Close Scope string_scope.

Record AM_Manager_Config := 
  mkAM_Man_Conf {
  am_manager_manifest   : Manifest ;
  am_manager_asp_bin    : FS_Location ;
  am_manager_log_level  : LogLevel ;
  (* am_manager_ipport       : IP_Port ; *)
}.

Record AM_Manager_St := 
  mkAM_Manager_St {
    am_manager_config : AM_Manager_Config;
  }.

Definition AM_Manager A := (Result (A * AM_Manager_St) string).
