module

public import Silmaril.SSA.AssertionPowerset.HeapTheory.Defs

public section

namespace Silmaril.SSA.AssertionPowerset.HeapTheory.Proofs

open _root_.SSA SSA.SepAlg Silmaril.Relational.UB

variable (D : Data) [DecidableEq D.Loc]

theorem valid : D.spec.Valid := by
  intro f a e
  cases f with
  | read => exact Heap.op_valid (.read a e)
  | write => exact Heap.op_valid (.write a.1 a.2)
  | alloc => exact Heap.op_valid (.alloc a)
  | free => exact Heap.op_valid (.free a)

private theorem split {l : D.Loc} {v : D.Val} {h : D.State} (hv : h.get l = some v) :
    Join (Heap.cell l v) (h.put l none) h :=
  Heap.union_cell.mpr ⟨Heap.get_put .., by rw [Heap.put_put, ← hv, Heap.put_get]⟩

private theorem read_precise (l : D.Loc) (Q : Post D.State D.Val) :
    raw (Heap.read l) Q ⊆ (readContract D l).req Q := by
  intro h q
  cases eq : h.get l with
  | none => simp [raw, Heap.read, eq] at q
  | some v =>
    have j := split D eq
    refine ⟨v, {h.put l none}, ⟨_, _, rfl, rfl, j⟩, ?_⟩
    rintro x a ⟨_, _, ⟨rfl, rfl⟩, rfl, k⟩
    rw [join_func k j]
    simpa [raw, Heap.read, eq] using q

private theorem write_precise (l : D.Loc) (v : D.Val) (Q : Post D.State Unit) :
    raw (Heap.write l v) Q ⊆ (contract D (.write l v)).req Q := by
  intro h q
  cases eq : h.get l with
  | none => simp [raw, Heap.write, eq] at q
  | some w =>
    refine ⟨(), {h.put l none}, ⟨_, _, ⟨w, rfl⟩, rfl, split D eq⟩, ?_⟩
    rintro ⟨⟩ a ⟨_, _, rfl, rfl, k⟩
    rw [(Heap.union_cell.mp k).2, Heap.put_put]
    simpa [raw, Heap.write, eq] using q

private theorem free_precise (l : D.Loc) (Q : Post D.State Unit) :
    raw (Heap.free l) Q ⊆ (contract D (.free l)).req Q := by
  intro h q
  cases eq : h.get l with
  | none => simp [raw, Heap.free, eq] at q
  | some w =>
    refine ⟨(), {h.put l none}, ⟨_, _, ⟨w, rfl⟩, rfl, split D eq⟩, ?_⟩
    rintro ⟨⟩ a ⟨_, _, rfl, rfl, k⟩
    rw [join_func k (join_comm (join_emp _))]
    simpa [raw, Heap.free, eq] using q

private theorem alloc_precise (v : D.Val) (Q : Post D.State D.Loc) :
    raw (Heap.alloc v) Q ⊆ (contract D (.alloc v)).req Q := by
  intro h q
  refine ⟨(), {h}, ⟨_, _, rfl, rfl, join_comm (join_emp _)⟩, ?_⟩
  rintro l a ⟨_, _, rfl, rfl, k⟩
  obtain ⟨hl, rfl⟩ := Heap.union_cell.mp k
  exact (Heap.wp_alloc ..).mp q l hl

theorem precise : D.spec.Precise := by
  intro f a Q
  cases f with
  | read => exact read_precise D a Q
  | write => exact write_precise D a.1 a.2 Q
  | alloc => exact alloc_precise D a Q
  | free => exact free_precise D a Q

variable {Γ : Ctx D.sig} {L : D.sig.LTy} {P : D.sig.CTy}
    {t s : LTm D.sig Γ L P} {U : D.spec.Refine Γ P} {Q : D.spec.Refine Γ (.lab L)}

theorem typed_iff : D.spec.Typed t U Q ↔ D.spec.Correct t U Q :=
  ⟨Spec.typed_sound (valid D), typing_complete (precise D)⟩

theorem complete {G : D.spec.Schemas} (g : D.spec.Models G) :
    D.spec.Proves G true t s U Q ↔ D.spec.Equivalent t s U Q :=
  relative_complete (precise D) (valid D) g

theorem typing_transfer (eq : ∀ γ x, Agree (U γ x) (D.spec.run t γ x) (D.spec.run s γ x)) :
    D.spec.Typed t U Q ↔ D.spec.Typed s U Q := by
  rw [typed_iff, typed_iff]
  constructor
  · intro h γ x a ha g w j
    rw [← eq γ x a ha g w j]
    exact h γ x ha g w j
  · intro h γ x a ha g w j
    rw [eq γ x a ha g w j]
    exact h γ x ha g w j

end Silmaril.SSA.AssertionPowerset.HeapTheory.Proofs
