module

public import Silmaril.X86.Datatype.Catalog.Defs
import Silmaril.Numeric.Ieee754.X87Extended80.Thms

public section

namespace Silmaril.Proofs.X86.Datatype.Catalog

open Silmaril.X86.Datatype Numeric Numeric.Ieee754

theorem toBits_ofBits (a : Scalar) (s : Signedness) (x : BitVec a.width) :
    a.toBits s (a.ofBits s x) = x := by
  cases a <;> first | rfl | exact X87Extended80.toBits_ofBits x

theorem ofBits_toBits (a : Scalar) (s : Signedness) (x : a.Storage s) :
    a.ofBits s (a.toBits s x) = x := by
  cases a <;> first | rfl | exact X87Extended80.ofBits_toBits x

theorem allPatterns_issue (a : Scalar) (h : a.allPatterns = true) (r : Unused)
    (x : BitVec a.width) : a.issue? r x = none := by
  cases a <;> first | rfl | contradiction

theorem valid_iff (l : Layout) (p : Profile l.bits) (x : BitVec l.bits) :
    l.valid p x = true ↔ p.availability = .available ∧ p.reserved x = false ∧
      p.inactive.rejects (l.upper x) = false ∧
      ∀ i : l.lanes.Index, i.val < l.active → l.scalar.issue? p.bcdUnused (l.lanes.get x i) = none := by
  cases ha : p.availability <;> simp [Layout.valid, Layout.issue?, ha]
  by_cases h : l.scalar.allPatterns = true
  · simp [h, allPatterns_issue _ h]
  · cases p.reserved x <;> cases p.inactive.rejects (l.upper x) <;> simp [h]

theorem decode?_isSome (l : Layout) (p : Profile l.bits) (s : Signedness)
    (x : BitVec l.bits) (i : l.lanes.Index) :
    (l.decode? p s x i).isSome = true ↔ l.valid p x = true ∧ i.val < l.active := by
  by_cases h : l.valid p x = true ∧ i.val < l.active
  · have hi := ((valid_iff l p x).1 h.1).2.2.2 i h.2
    simp [Layout.decode?, h.1, h.2, hi]
  · simp [Layout.decode?, h]

theorem digits_valid (b : Bcd) (r : Unused) (x : BitVec b.bits) (h : b.issue? r x = none) :
    ∀ d ∈ b.digits x, d < 10 := by
  unfold Bcd.issue? at h
  split at h
  · contradiction
  split at h
  · contradiction
  simpa using h

theorem coefficient_bound (ds : List Nat) (h : ∀ d ∈ ds, d < 10) :
    ds.foldr (fun d acc => d + 10 * acc) 0 < 10 ^ ds.length := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    have hd := h d (by simp)
    have ht := ih (fun e he => h e (List.mem_cons_of_mem d he))
    simp only [List.foldr_cons, List.length_cons, Nat.pow_succ]
    omega

theorem row_mem (r : Row) : r ∈ Row.all := by
  rcases r with ⟨g, i⟩
  have hg : g ∈ Group.all := by cases g <;> decide
  exact List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩

end Silmaril.Proofs.X86.Datatype.Catalog
