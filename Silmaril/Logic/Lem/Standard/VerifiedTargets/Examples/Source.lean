module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Examples.Defs
public import Silmaril.Logic.Lem.CrossTarget.Defs
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Kernel replay with two different selected printers -/

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Examples

open Core
open scoped Shallow
variable (isa : Bool)

theorem linked : linkSources (target isa) _ = .ok (project isa) :=
  files.standard_ok (by cases isa <;> decide +kernel)

/-- The two real links also pass the manual's joint signature profile. -/
theorem consistent : CrossTarget.Consistent (project false) (project true) true :=
  (Shallow.success (CrossTarget.compare (project false) (project true) true) (by decide +kernel)).val.down

theorem installed : Development.installs (history isa) = true := by
  cases isa <;> lem_rfl

theorem sites : (project isa).foreignSites.map (fun j => (termKey? j, printer j)) =
    [(some ["List", "::"], some (if isa then "#" else "::"))] := by
  cases isa <;> lem_rfl

theorem canonical : (cons isa).key = ["List", "::"] := by
  cases isa <;> lem_rfl

theorem cons_value (δ : TyEnv 1) :
    (world isa).runtime _ (cons isa).symbol δ = List.cons := by
  cases isa <;> lem_rfl

theorem retained : unfoldTerm (history isa) (retain isa) (body isa) = .global (ref isa) := by
  apply Term.erase_injective
  apply instance_sound ((history isa).trackKeys (fun _ _ => none)) _ (ref isa) (cons isa).found
  cases isa <;> lem_rfl

/-- Tag new installations in the nested sum. The initial vocabulary
is tagged false and each batch enters through the right injection. -/
private def isNew {u v : Elaboration.World} {F : Fragment} (e : Elaboration.Extension u v)
    (prev : ∀ s, F.Const s → Bool) : ∀ s, (inputs e F primitivesOnly).Const s → Bool :=
  match e with
  | .id .. | .note .. | .replace .. | .add .. => prev
  | .install .. => fun s => Sum.elim (prev s) (fun _ => true)
  | .comp f g => isNew g (isNew f prev)

def origins (k : Elaboration.Key) : Option (List Bool) := ((world isa).lookup k).map fun ⟨s, c⟩ =>
  let t := Term.global (Γ := (Fin.elim0 : Ctx s.arity 0)) (Ref.mk (F := (world isa).frag) s c Ty.param)
  let u := Elaboration.World.start (project isa).prepared.rules (project isa).prepared.types
  (Lem.ToHOL.refs (residual (history isa) t)).map fun (r : Ref (Imports (history isa)) s.arity) =>
    isNew (F := u.frag) (history isa) (fun _ _ => false) _ r.sym

theorem uses_initial : origins isa ["Client", "prepend"] = some [false] := by
  cases isa <;> lem_rfl

theorem uses_installed : origins isa ["Client", "sample"] = some [true] := by
  cases isa <;> lem_rfl

theorem outcome (yes : Bool) : (claim isa yes).claim.run = yes := by
  cases isa <;> cases yes <;> lem_rfl

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Examples
