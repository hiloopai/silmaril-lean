module

public import Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Thms
public import Silmaril.Logic.Lem.Library.Collections.Catalog.Thms

/-! # Set iteration at the collection library's Core carriers -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Sets.Iteration
open Core
variable {D : TypeModel} (h : Carriers D) (t : Surface.Target) (δ : TyEnv 1)
local notation "a" => Ty.param 0

noncomputable section
/-- Characteristic interpretation of the actual Core set values. -/
def carrier : Val δ (set a) ≃ Set (Val δ a) where
  toFun := h.elts δ a
  invFun := h.encode δ a
  left_inv := h.encode_elts δ a
  right_inv := h.elts_encode δ a

variable (f : Val δ (set a) → Val δ (set a))

def decoded := (carrier h δ) ∘ f ∘ (carrier h δ).symm

def included (x y : Val δ (set a)) : Bool := h.subset δ x y

/-- A single conditional as written in the two source definitions.
The union slot is common to the executable and mathematical supplies. -/
def branch (k : Val δ (set a) → Val δ (set a)) (x : Val δ (set a)) : Val δ (set a) :=
  let fx := f x
  if included h δ fx x then x else k ((h.executable t none .union).get rfl δ fx x)

end
end Silmaril.Logic.Lem.Library.Collections.Sets.Iteration
