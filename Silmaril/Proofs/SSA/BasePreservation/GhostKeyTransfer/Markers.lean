module

public import Silmaril.Proofs.SSA.BasePreservation.GhostKeyTransfer.Restriction

/-! Use a heap of numbers covering the reserved keys and the ambient
domain when invoking availability or room. Only compatibility matters.
This heap is never supplied to the producer. -/

public section
namespace SSA.BasePreservation.GhostKeyTransfer.Proofs
open Nom Ref SSA.Std Escape SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}
  {H F : Assn (model N) Γ} {P : Assn (model N) (A :: Γ)} {Q : Assn (model N) (A :: Addr :: Γ)}

private def markers (D : Finset N) : Heap N where
  dom := D
  val i := if i ∈ D then some (.num 0) else none
  hdom i := by simp

private theorem support (D : Finset N) : supp (𝔸 := N) (markers D) = D := by
  rw [Heap.supp_eq]
  have eq : (markers D).rng = ∅ := by
    ext i
    simp only [Heap.rng, Finset.mem_biUnion, markers, Finset.notMem_empty, iff_false]
    rintro ⟨z, hz, k⟩
    simp [hz, Val.names] at k
  rw [eq, Finset.union_empty]
  rfl

omit [Infinite N] in
private theorem fits {w q u : Heap N} {D : Finset N} (j : Join (markers (w.dom ∪ D)) q u) :
    Disjoint q.dom D ∧ Join w q (w.union q) := by
  obtain ⟨a, b⟩ := Finset.disjoint_union_left.mp (Heap.join_iff.mp j).1
  exact ⟨b.symm, Heap.join_iff.mpr ⟨a, rfl⟩⟩

theorem avail (h : Reservation H) (a : P.Avail) : (P.and H.wk).Avail := by
  intro γ w
  obtain ⟨D, _, ok⟩ := h γ
  obtain ⟨v, q, hq, _, j⟩ := a γ (markers (w.dom ∪ D))
  obtain ⟨s, k⟩ := fits j
  exact ⟨v, q, ⟨hq, (ok _).mpr s⟩, _, k⟩

theorem availNu (h : Reservation H) (a : Q.AvailNu) : (Q.and H.wk.wk).AvailNu := by
  intro γ w y hy hw
  obtain ⟨D, sub, ok⟩ := h γ
  have t : y ∉ supp (𝔸 := N) (markers (w.dom ∪ D)) := by
    rw [support, Finset.mem_union, not_or]
    exact ⟨fun k => hw (Heap.dom_subset_supp w k), fun k => hy (sub k)⟩
  obtain ⟨v, q, hq, _, j⟩ := a γ (markers (w.dom ∪ D)) y hy t
  obtain ⟨s, k⟩ := fits j
  exact ⟨v, q, ⟨hq, (ok _).mpr s⟩, _, k⟩

theorem room (h : Reservation H) (a : F.Room P) : (F.and H).Room (P.and H.wk) := by
  rintro γ p ⟨hp, safe⟩ w u j
  obtain ⟨D, _, ok⟩ := h γ
  let f := markers (w.dom ∪ D)
  have t : Join f p (f.union p) := Heap.join_iff.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨(Heap.join_iff.mp j).1, ((ok _).mp safe).symm⟩, rfl⟩
  obtain ⟨v, q, hq, _, k⟩ := a γ p hp f _ t
  obtain ⟨s, b⟩ := fits k
  exact ⟨v, q, ⟨hq, (ok _).mpr s⟩, _, b⟩

theorem fixed (h : Reservation H) (a : AllocationKeys.FixedKeys F) : Agrees H F := by
  intro γ p q hp hq k
  obtain ⟨D, _, ok⟩ := h γ
  rw [ok, ← a γ p q hp hq]
  exact (ok _).mp k

end SSA.BasePreservation.GhostKeyTransfer.Proofs
