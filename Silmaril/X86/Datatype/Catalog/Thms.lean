module

public import Silmaril.X86.Datatype.Catalog.Defs
public import Silmaril.X86.Datatype.Packed.Thms
import Silmaril.Proofs.X86.Datatype.Catalog.Basic

public section

namespace Silmaril.X86.Datatype

open Numeric

namespace Scalar

variable (a : Scalar) (s : Signedness)

@[simp] theorem toBits_ofBits (x : BitVec a.width) : a.toBits s (a.ofBits s x) = x :=
  Proofs.X86.Datatype.Catalog.toBits_ofBits a s x

@[simp] theorem ofBits_toBits (x : a.Storage s) : a.ofBits s (a.toBits s x) = x :=
  Proofs.X86.Datatype.Catalog.ofBits_toBits a s x

theorem allPatterns_issue (h : a.allPatterns = true) (r : Unused) (x : BitVec a.width) :
    a.issue? r x = none :=
  Proofs.X86.Datatype.Catalog.allPatterns_issue a h r x

end Scalar

namespace Layout

variable (l : Layout) (s : Signedness)

theorem slot_count : l.bits / l.scalar.width = l.slots :=
  Nat.mul_div_cancel_left l.slots l.scalar.width_pos

theorem active_le_slots : l.active ≤ l.slots := by unfold active; split <;> simp

@[simp] theorem get_put (x : BitVec l.bits) (i : l.lanes.Index) (y : l.scalar.Storage s) :
    l.get s (l.put s x i y) i = y := by simp [get, put]

theorem get_put_ne (x : BitVec l.bits) {i j : l.lanes.Index} (h : i ≠ j)
    (y : l.scalar.Storage s) : l.get s (l.put s x i y) j = l.get s x j := by
  simp [get, put, Packed.get_put_ne _ _ h]

@[simp] theorem get_pack (f : l.lanes.Index → l.scalar.Storage s) (i : l.lanes.Index) :
    l.get s (l.pack s f) i = f i := by simp [get, pack]

@[simp] theorem pack_get (x : BitVec l.bits) : l.pack s (l.get s x) = x := by
  simp [pack, get]

/-- Intrinsic all-pattern validity suffices under the diagram profile alone. -/
theorem valid_diagram (h : l.scalar.allPatterns = true) (x : BitVec l.bits) :
    l.valid .diagram x = true := by
  simp [valid, issue?, Profile.diagram, Unused.rejects, h]

variable (p : Profile l.bits) (x : BitVec l.bits)

/-- Necessary and sufficient conditions for acceptance of the whole image. -/
theorem valid_iff :
    l.valid p x = true ↔ p.availability = .available ∧ p.reserved x = false ∧
      p.inactive.rejects (l.upper x) = false ∧
      ∀ i : l.lanes.Index, i.val < l.active → l.scalar.issue? p.bcdUnused (l.lanes.get x i) = none :=
  Proofs.X86.Datatype.Catalog.valid_iff l p x

theorem decode?_isSome (i : l.lanes.Index) :
    (l.decode? p s x i).isSome = true ↔ l.valid p x = true ∧ i.val < l.active :=
  Proofs.X86.Datatype.Catalog.decode?_isSome l p s x i

theorem decode?_rejected (i : l.lanes.Index) (h : l.issue? p x ≠ none) :
    l.decode? p s x i = none := by simp [decode?, valid, h]

theorem decode?_inactive (i : l.lanes.Index) (h : l.active ≤ i.val) :
    l.decode? p s x i = none := by simp [decode?, Nat.not_lt.mpr h]

/-- A profile may reserve a whole image. The semantic frame law needs acceptance on both sides. -/
theorem decode?_put_ne {i j : l.lanes.Index} (h : i ≠ j) (y : l.scalar.Storage s)
    (hx : l.valid p x = true) (hy : l.valid p (l.put s x i y) = true) :
    l.decode? p s (l.put s x i y) j = l.decode? p s x j := by
  unfold decode?
  rw [hx, hy]
  simp only [put, Packed.get_put_ne _ _ h]

end Layout

namespace Bcd

variable (b : Bcd) (rule : Unused) (x : BitVec b.bits)

theorem digits_valid (h : b.issue? rule x = none) : ∀ d ∈ b.digits x, d < 10 :=
  Proofs.X86.Datatype.Catalog.digits_valid b rule x h

theorem coefficient_bound (h : b.issue? rule x = none) :
    (b.digits x).foldr (fun d acc => d + 10 * acc) 0 < 10 ^ b.count := by
  simpa [digits] using
    Proofs.X86.Datatype.Catalog.coefficient_bound (b.digits x) (digits_valid b rule x h)

end Bcd

theorem Row.mem_all (r : Row) : r ∈ Row.all :=
  Proofs.X86.Datatype.Catalog.row_mem r

theorem Row.lookup (r : Row) : r.group.row? (r.index.val + 1) = some r := by
  cases r; simp [Group.row?]

theorem Row.count : Row.all.length = 56 := by decide +kernel

theorem Row.distinct : Row.all.Nodup := by decide +kernel

theorem Row.nonempty (r : Row) : 0 < r.layout.active := by
  have h : Row.all.all (fun t => 0 < t.layout.active) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h r r.mem_all)

end Silmaril.X86.Datatype
