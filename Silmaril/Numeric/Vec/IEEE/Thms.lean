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

@[devectorize] theorem sqrt_apply :
    sqrt mode x i = Binary.sqrtWith mode (x i) := rfl

@[devectorize] theorem fma_apply (z : Vec (Binary F) n) :
    fma mode x y z i = Binary.fmaWith mode (x i) (y i) (z i) := rfl

@[devectorize] theorem convert_apply {G : Std.Interchange} :
    convert (G := G) mode x i = Binary.convertWith mode (x i) := rfl

@[devectorize] theorem ofInt_apply (a : Vec Int n) :
    ofInt (F := F) mode a i = Binary.ofIntWith mode (a i) := rfl

@[devectorize] theorem toInt_apply (policy : Std.IntOverflowPolicy) (t : Std.IntFormat)
    (exact : Bool) :
    toInt mode policy t exact x i = Binary.toIntWith mode policy t exact (x i) := rfl

theorem sqrt_spec :
    Std.Deliver F.fmt .afterRounding mode (Std.exactSqrt (x i).datum)
      (values (sqrt mode x) i).datum (flags (sqrt mode x) i) :=
  Binary.sqrtWith_spec mode (x i)

theorem fma_spec (z : Vec (Binary F) n) :
    Std.Deliver F.fmt .afterRounding mode (Std.exactFma true mode (x i).datum (y i).datum (z i).datum)
      (values (fma mode x y z) i).datum (flags (fma mode x y z) i) :=
  Binary.fmaWith_spec mode (x i) (y i) (z i)

theorem convert_spec (G : Std.Interchange) :
    let r := convert (G := G) mode x
    Std.Deliver G.fmt .afterRounding mode (Std.exactConvert (x i).datum)
      (values r i).datum (flags r i) :=
  Binary.convertWith_spec mode (x i)

theorem ofInt_spec (a : Vec Int n) :
    let r := ofInt (F := F) mode a
    Std.Deliver F.fmt .afterRounding mode (Std.exactOfInt (a i))
      (values r i).datum (flags r i) :=
  Binary.ofIntWith_spec mode (a i)

theorem toInt_spec (policy : Std.IntOverflowPolicy) (t : Std.IntFormat) (exact : Bool) :
    let r := toInt mode policy t exact x
    (values r i, flags r i) = Std.toInt policy t mode exact (x i).datum :=
  Binary.toIntWith_spec mode policy t exact (x i)

end Silmaril.Numeric.Vec.IEEE
