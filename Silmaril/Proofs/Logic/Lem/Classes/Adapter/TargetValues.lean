module

public import Silmaril.Logic.Lem.Classes.Adapter.TargetValues.Defs
import Silmaril.Logic.Lem.Library.Standard.Numeral.Thms
import all Silmaril.Logic.Lem.Library.Standard.Numeral.Defs
import all Silmaril.Logic.Lem.Shallow.Standard

/-! The numeral payload is a primitive of the world in which its
body was compiled. The imported conversion has a scalar equation in
the final world. Retain both worlds for the reduction. -/

public section
namespace Silmaril.Logic.Lem.Classes.Adapter.TargetValues.Proofs
open Core Elaboration
open scoped Shallow

noncomputable section
attribute [local irreducible] project

open Library.Standard.Numeral

private def instanceSite : Job → Bool
  | .install s ⟨_, .instanceDef ..⟩ _ => s.path == ["Classes3"]
  | _ => false

private def holSite : Job → Bool
  | .definition key .. => key == ["Classes3", "inst_hol"]
  | _ => false

private def instanceWorld (isa : Bool) :=
  (locate (project isa) instanceSite).get (by cases isa <;> lem_rfl)

private def ownWorld (isa : Bool) :=
  (locate (project isa) (if isa then instanceSite else holSite)).get (by cases isa <;> lem_rfl)

private def fromRef (isa : Bool) :=
  (Shallow.value? (project isa).development op.key op.scheme).get (by cases isa <;> lem_rfl)

-- HOL's second field calls a saved definition with another empty
-- type substitution. Keep the exact functions for kernel reduction.
private def empty : TyEnv 0 := fun _ => ⟨Bool, false⟩

private def ownArgs (isa : Bool) : TyEnv 0 :=
  if isa then empty else fun i => @Ty.denote 0 (project isa).prepared.types empty (Fin.elim0 i)

private theorem value (isa : Bool) (w : Prefix (project isa)) (δ : TyEnv 0) (k : Nat) :
    number (project isa) (fromRef isa) w empty δ k = k :=
  number_eq _ _ (by cases isa <;> lem_rfl) (by cases isa <;> lem_rfl) _ _ _ _

theorem own_value (isa x : Bool) : own isa x = if isa then 1 else 2 := by
  calc
    own isa x = number (project isa) (fromRef isa) (ownWorld isa) empty (ownArgs isa)
        (if isa then 1 else 2) := by cases isa <;> lem_rfl
    _ = _ := value isa _ _ _

theorem common_value (isa x : Bool) : common isa x = 0 := by
  calc
    common isa x = number (project isa) (fromRef isa) (instanceWorld isa) empty empty 0 := by
      cases isa <;> lem_rfl
    _ = 0 := value isa _ _ _

end
end Silmaril.Logic.Lem.Classes.Adapter.TargetValues.Proofs
