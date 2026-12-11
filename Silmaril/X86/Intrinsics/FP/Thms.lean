module

public import Silmaril.X86.Intrinsics.FP.Defs
public import Silmaril.X86.Datatype.Packed.Thms

public section

namespace Silmaril.X86.Intrinsics

open Numeric.Ieee754

theorem Output.raised_iff {bits n} (r : Output bits n) (e : Exception) :
    r.raised.contains e = true ↔ ∃ i, (r.flags i).contains e = true := by
  simp [Output.raised, List.any_eq_true]

namespace FP

variable {bits : Nat} {F : Std.Interchange} (p : FP bits F)

@[simp] theorem read_pack (f : p.Index → Binary F) (i : p.Index) :
    p.read (p.pack f) i = f i := by simp [read, pack]

@[simp] theorem pack_read (x : BitVec bits) : p.pack (p.read x) = x := by
  simp [pack, read]

theorem read_bits (x : BitVec bits) (i : p.Index) :
    (p.read x i).bits = x.extractLsb' (i.val * (F.w + F.t + 1)) (F.w + F.t + 1) :=
  p.lanes.get_eq_extract x i

variable (form : Form bits) (upper old : BitVec bits) (m : Mask) (sae : Bool)
  (f : p.Index → Result (Binary F)) (i : p.Index)

@[simp] theorem read_run :
    p.read (p.run form upper old m sae f).value i = (p.lane form upper old m sae f i).value :=
  p.read_pack _ i

@[simp] theorem flags_run :
    (p.run form upper old m sae f).flags i = (p.lane form upper old m sae f i).flags := rfl

theorem lane_active (h : form.copies i.val = false) (a : m.active i.val = true) :
    p.lane form upper old m sae f i = if sae then .pure (f i).value else f i := by
  simp [lane, h, a]

theorem lane_inactive (h : form.copies i.val = false) (a : m.active i.val = false) :
    p.lane form upper old m sae f i = .pure ⟨m.fallback (p.lanes.get old i)⟩ := by
  simp [lane, h, a]

theorem lane_upper (h : form.copies i.val = true) :
    p.lane form upper old m sae f i = .pure (p.read upper i) := by
  simp [lane, h]

/-- Changing the kernel at any ignored or masked-off lane preserves the entire output. -/
theorem run_congr (g : p.Index → Result (Binary F))
    (h : ∀ j, form.copies j.val = false → m.active j.val = true → f j = g j) :
    p.run form upper old m sae f = p.run form upper old m sae g := by
  have eq : p.lane form upper old m sae f = p.lane form upper old m sae g := by
    funext j; cases c : form.copies j.val <;> cases a : m.active j.val <;> simp [lane, c, a, h]
  unfold run; rw [eq]

@[simp] theorem read_arith (op : Op) (rc : RoundingMode) (x y : BitVec bits) :
    p.read (p.arith op (.supplied rc) x y).value i =
      (op.eval rc (p.read x i) (p.read y i)).value :=
  p.read_pack _ i

@[simp] theorem flags_arith (op : Op) (rc : RoundingMode) (x y : BitVec bits) :
    (p.arith op (.supplied rc) x y).flags i =
      (op.eval rc (p.read x i) (p.read y i)).flags := rfl

theorem fused231_single_delivery (rc : RoundingMode) (d x y : BitVec bits) :
    p.read (p.fused .madd .o231 (.supplied rc) d x y).value i =
      (ofOutcome F (Std.runOp F.encoding (Std.Isa.x86SSE.nan F.encoding) .afterRounding rc
        [(p.read x i).fields, (p.read y i).fields, (p.read d i).fields] (Std.exactFma false rc
        (p.read x i).datum (p.read y i).datum (p.read d i).datum))).value :=
  p.read_pack _ i

/-- The interval arithmetic bridge. The NaN policy is immaterial off NaN results. -/
theorem ofOutcome_runOp (rc : RoundingMode) (ins : List Std.Fields) (e : Std.Exact ℚ)
    (h : (Std.deliverQ F.fmt .afterRounding rc e).1.isNaN = false) :
    ofOutcome F (Std.runOp F.encoding (Std.Isa.x86SSE.nan F.encoding) .afterRounding rc ins e)
      = Binary.deliver F rc e := by
  simp only [Std.runOp, Std.Interchange.encoding, h, Bool.false_eq_true, ↓reduceIte]
  rfl

end FP
end Silmaril.X86.Intrinsics
