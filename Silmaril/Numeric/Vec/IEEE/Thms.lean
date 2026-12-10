module

public import Silmaril.Numeric.Vec.IEEE.Defs
public import Silmaril.Numeric.Vec.Thms
public import Silmaril.Numeric.Ieee754.Thms

/-! # Lane results and their IEEE delivery specifications -/

public section

namespace Silmaril.Numeric.Vec.IEEE

open Ieee754

variable {α : Type*} {n : Nat} {F : Std.Interchange}

@[devectorize] theorem values_apply (r : Vec (Result α) n) (i : Fin n) :
    values r i = (r i).value := rfl

@[devectorize] theorem flags_apply (r : Vec (Result α) n) (i : Fin n) :
    flags r i = (r i).flags := rfl

@[devectorize] theorem masked_apply (mask : Mask n) (r : Vec (Result α) n)
    (x : Vec α n) (i : Fin n) :
    masked mask r x i = if mask i then r i else Result.pure (x i) := rfl

@[devectorize] theorem value_ite (c : Prop) [Decidable c] (r s : Result α) :
    (if c then r else s).value = if c then r.value else s.value := by split <;> rfl

@[devectorize] theorem flags_ite (c : Prop) [Decidable c] (r s : Result α) :
    (if c then r else s).flags = if c then r.flags else s.flags := by split <;> rfl

@[devectorize] theorem value_pure (a : α) : (Result.pure a).value = a := rfl

@[devectorize] theorem flags_pure (a : α) : (Result.pure a).flags = Flags.empty := rfl

theorem values_masked_apply (mask : Mask n) (r : Vec (Result α) n)
    (x : Vec α n) (i : Fin n) :
    values (masked mask r x) i = if mask i then (r i).value else x i := by
  rw [values_apply, masked_apply]
  split <;> rfl

theorem flags_masked_apply (mask : Mask n) (r : Vec (Result α) n)
    (x : Vec α n) (i : Fin n) :
    flags (masked mask r x) i = if mask i then (r i).flags else Flags.empty := by
  rw [flags_apply, masked_apply]
  split <;> rfl

/-- No information is lost by exposing the two lane tuples separately. -/
theorem results_ext {r s : Vec (Result α) n}
    (hv : values r = values s) (hf : flags r = flags s) : r = s := by
  funext i
  exact congrArg₂ Result.mk (congrFun hv i) (congrFun hf i)

variable (mode : RoundingMode) (x y : Vec (Binary F) n) (i : Fin n)

@[devectorize] theorem add_apply :
    add mode x y i = Binary.addWith mode (x i) (y i) := rfl

@[devectorize] theorem sub_apply :
    sub mode x y i = Binary.subWith mode (x i) (y i) := rfl

@[devectorize] theorem mul_apply :
    mul mode x y i = Binary.mulWith mode (x i) (y i) := rfl

@[devectorize] theorem div_apply :
    div mode x y i = Binary.divWith mode (x i) (y i) := rfl

theorem add_spec :
    Std.Deliver F.fmt .afterRounding mode (Std.exactAdd mode (x i).datum (y i).datum)
      (values (add mode x y) i).datum (flags (add mode x y) i) :=
  Binary.addTo_spec F mode (x i) (y i)

theorem sub_spec :
    Std.Deliver F.fmt .afterRounding mode (Std.exactSub mode (x i).datum (y i).datum)
      (values (sub mode x y) i).datum (flags (sub mode x y) i) :=
  Binary.subTo_spec F mode (x i) (y i)

theorem mul_spec :
    Std.Deliver F.fmt .afterRounding mode (Std.exactMul (x i).datum (y i).datum)
      (values (mul mode x y) i).datum (flags (mul mode x y) i) :=
  Binary.mulTo_spec F mode (x i) (y i)

theorem div_spec :
    Std.Deliver F.fmt .afterRounding mode (Std.exactDiv (x i).datum (y i).datum)
      (values (div mode x y) i).datum (flags (div mode x y) i) :=
  Binary.divTo_spec F mode (x i) (y i)

end Silmaril.Numeric.Vec.IEEE
