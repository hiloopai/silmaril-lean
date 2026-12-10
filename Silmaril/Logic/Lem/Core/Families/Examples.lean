module

public import Silmaril.Logic.Lem.Core.Library.Thms
public import Silmaril.Logic.Lem.Core.ToHOL.Thms

/-! # Distinct identities with a common carrier and a sized library type -/

@[expose] public section

namespace Silmaril.Logic.Lem.Core.Examples.Families

abbrev userId : TypeCtor := ⟨["User"], "id", 0, 0⟩
abbrev itemId : TypeCtor := ⟨["Item"], "id", 0, 0⟩

def user : Ty 0 := .named userId Fin.elim0 Fin.elim0
def item : Ty 0 := .named itemId Fin.elim0 Fin.elim0

local instance : TypeModel := ⟨fun _ _ _ => ⟨Nat, 0⟩⟩

example : Val Fin.elim0 user = Val Fin.elim0 item := rfl

theorem separate (F : Fragment) : ToHOL.ty F user ≠ ToHOL.ty F item :=
  fun e => (by decide : userId ≠ itemId) (ToHOL.named_head_inj e).1

/-- The identity function on user IDs applied to an item ID. -/
def mismatch : Linked Data.fragment 0 1 := .app (.lam user (.var 0)) (.var 0)

example : mismatch.infer (fun _ => item) = none := rfl

abbrev vec : TypeCtor := ⟨["Library"], "vec", 1, 1⟩

def vecMeaning : vec.Meaning := fun sizes args =>
  ⟨Fin (sizes 0) → (args 0).carrier, fun _ => (args 0).point⟩

@[instance_reducible] def vectors : TypeModel := TypeModel.unit.bind vec vecMeaning

/-- A type parameter and a numeric parameter play different roles. -/
def vectorTy (k : Nat) : Ty 1 :=
  .specialize vec (fun _ => .add (.mul (.lit 2) (.var 0)) (.lit 1))
    (fun (_ : Fin 1) => k) Ty.param

theorem vector_carrier (k : Nat) (δ : TyEnv 1) :
    @Val _ vectors δ (vectorTy k) = (Fin (2 * k + 1) → (δ 0).carrier) := by
  simp only [vectorTy, Ty.specialize, Val, Ty.denote, TypeModel.bind_self]
  rfl

def vectorId (k : Nat) : Term Data.fragment Fin.elim0 (.arr (vectorTy k) (vectorTy k)) :=
  .lam (.var 0)

example (k : Nat) : (vectorId k).erase.infer Fin.elim0 = some ⟨_, vectorId k⟩ :=
  (vectorId k).infer_erase

example : (vectorId 2).erase.check Fin.elim0 (.arr (vectorTy 3) (vectorTy 3)) = none := rfl

end Silmaril.Logic.Lem.Core.Examples.Families
