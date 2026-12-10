module

public import Silmaril.X86.Intrinsics.Words.Defs
public import Silmaril.X86.Datatype.Vec.Defs
public import Silmaril.Numeric.Vec.IEEE.Defs

/-! Optional correspondence with the portable finite-tuple model. -/

@[expose] public section

namespace Silmaril.X86.Intrinsics.VecBridge

open Numeric Numeric.Ieee754

variable {bits n : Nat} {F : Std.Interchange} (p : FP bits F)

/-- Copied scalar slots have priority over merging and zeroing. -/
def active (form : Form bits) (m : Mask) : Vec.Mask n :=
  fun i => !form.copies i.val && m.active i.val

def pass (form : Form bits) (upper old : BitVec bits) (m : Mask) :
    Vec (Binary F) (bits / (F.w + F.t + 1)) :=
  fun i => if form.copies i.val then p.read upper i else ⟨m.fallback (p.lanes.get old i)⟩

def observe (form : Form bits) (upper old : BitVec bits) (m : Mask) (sae : Bool)
    (v : p.Index → Result (Binary F)) :=
  let selected := Vec.IEEE.masked (active form m)
    (Vec.map (fun r => if sae then Result.pure r.value else r) v) (pass p form upper old m)
  Output.mk (p.lanes.packVec Binary.bits (Vec.IEEE.values selected)) (Vec.IEEE.flags selected)

/-- The portable IEEE path uses canonical arithmetic NaNs. -/
def portable (op : FP.Op) (rc : RoundingMode) (x y : Vec (Binary F) n) :
    Vec (Result (Binary F)) n :=
  match op with
  | .add => Vec.IEEE.add rc x y
  | .sub => Vec.IEEE.sub rc x y
  | .mul => Vec.IEEE.mul rc x y
  | .div => Vec.IEEE.div rc x y
  | .sqrt => Vec.IEEE.sqrt rc y

/-- Guard the delivered datum before either profile handles its encoding. -/
def nonNaN (op : FP.Op) (rc : RoundingMode) (x y : Binary F) : Prop :=
  let ok := fun e => (Std.deliverQ F.fmt .afterRounding rc e).1.isNaN = false
  match op with
  | .add => ok (Std.exactAdd rc x.datum y.datum)
  | .sub => ok (Std.exactSub rc x.datum y.datum)
  | .mul => ok (Std.exactMul x.datum y.datum)
  | .div => ok (Std.exactDiv x.datum y.datum)
  | .sqrt => (Std.sqrtQ F.fmt .afterRounding rc y.datum).1.isNaN = false

end Silmaril.X86.Intrinsics.VecBridge
