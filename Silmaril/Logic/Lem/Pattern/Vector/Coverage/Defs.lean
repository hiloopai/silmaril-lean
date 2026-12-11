module

public import Silmaril.Logic.Lem.Datatype.Adapter.Coverage.Thms
public import Silmaril.Logic.Lem.Numeric.Vector.Thms

/-! # One observation subtree per fixed-width vector element -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Vector
open Core Datatype.Adapter
open Numeric (vectorHead)
variable {D : TypeModel} {F : Fragment} {n : Nat}

def cells {α : Type} {w : Nat} (κ : α → Bits) (xs : Fin w → α) (j : Nat) : Bits :=
  if h : j < w then κ (xs ⟨j, h⟩) else .zero

def read (base : TypeModel) : Coverage.Reader (Numeric.Vector.types base) vectorHead :=
  fun _ _ κ xs => Coverage.code 0 (cells (κ 0) xs)

/-- Agreement on the entire subtree, including tests of nested lists,
products and instantiated nominal constructors. -/
def Indexed [O : @Observations D] {M : @Model D F} (V : VectorFamily M n) : Prop :=
  ∀ (w : Nat) (i : Fin w) (δ : TyEnv n) (xs : Val δ (V.ty w)) (p : Path),
    observe δ V.elem ((V.index w i).get.value M δ xs) p =
      observe δ (V.ty w) xs (Coverage.slotPath i.val ++ p)

/-- Retain every original operation and law. Only coverage metadata changes. -/
def withRoutes [O : @Observations D] {M : @Model D F} (V : VectorFamily M n)
    (h : Indexed V) : VectorFamily M n :=
  { V with index w i := { V.index w i with
      route? := some ⟨[], Coverage.slotPath i.val, fun δ xs _ => ⟨_, rfl, h w i δ xs⟩⟩ } }

end Silmaril.Logic.Lem.Pattern.Vector
