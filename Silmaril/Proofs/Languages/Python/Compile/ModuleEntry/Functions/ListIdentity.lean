module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Defs

public section
namespace Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions

open Silmaril.Languages.Python.Compile
open Silmaril.Languages.Python.Compile.ModuleEntry
open Silmaril.Languages.Python.Compile.ModuleEntry.Functions
open Silmaril.Languages.Python.Source (Scope)

/-- A checked raise cannot be one of the ordinary literal-arm statements. -/
theorem ordinaryIf_listIdentity_none {scope : Scope} {condition yes no actions}
    (checked : ModuleEntry.Translation scope [.if_ condition yes no] actions) :
    ListIdentity.check? scope (.if_ condition yes no) = none := by
  cases ListIdentity.check? scope (.if_ condition yes no) with
  | none => rfl
  | some candidate =>
    obtain ⟨guard, translated⟩ := candidate
    cases translated with
    | guarded _ raised => cases raised <;> cases checked <;> contradiction

end Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions
