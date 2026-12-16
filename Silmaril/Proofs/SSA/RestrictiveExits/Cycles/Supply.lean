module

public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Fix

/-! Fresh witnesses for every prescribed interval, even with an ambient heap. -/

@[expose] public section
namespace SSA.HeapTest

open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

open World
variable {D E : World 𝔸} {w v u : Heap 𝔸} {X : Type} [Nominal 𝔸 X]

@[simp] theorem knows_name (a : 𝔸) : D.Knows a ↔ a ∈ D.names := by simp [Knows, supp_name]

theorem known_join (j : Join v w u) : D.Knows u ↔ D.Knows v ∧ D.Knows w := by
  simp [Knows, Heap.w1 _ _ _ j, Set.union_subset_iff]

theorem known_dom (h : D.Knows w) {a} (i : a ∈ w.dom) : a ∈ D.names :=
  h (Heap.dom_subset_supp w i)

theorem known_set {a : 𝔸} {x : Val 𝔸} (h : D.Knows w) (i : a ∈ D.names) (k : D.Knows x) :
    D.Knows (w.set a x) := by
  intro b t
  rcases Finset.mem_insert.mp (Heap.supp_set_subset w a x t) with rfl | t
  · exact i
  exact (Finset.mem_union.mp t).elim (fun l => h l) (fun l => k l)

theorem supply {P : Fam 𝔸 X (Heap 𝔸)} (i : D.Grows E) (h : D.Knows w)
    (p : ∃ x v, v ∈ P.sat x ∧ ∃ u, Join w v u) :
    ∃ B x u, D.Binds E B ∧ takeIn P B w x u := by
  obtain ⟨x, v, m, u, j⟩ := p
  obtain ⟨π, f, g⟩ := moveSet _ i.2 (supp P) (supp (x, v) \ supp P) Finset.sdiff_disjoint
  have d : Disjoint (π • v).dom w.dom := by
    rw [Heap.smul_dom, Finset.disjoint_left]
    rintro _ a b
    obtain ⟨z, k, rfl⟩ := Finset.mem_map.mp a
    change π z ∈ w.dom at b
    by_cases t : z ∈ supp P
    · rw [f z t] at b
      exact Heap.not_mem_right (join_comm j) k b
    have l : z ∈ supp (x, v) := by rw [supp_prod]; exact Finset.mem_union_right _ (Heap.dom_subset_supp v k)
    exact (g z (Finset.mem_sdiff.mpr ⟨l, t⟩)).2 (known_dom h b)
  refine ⟨_, π • x, _, ?_, π • v, Fam.smul_mem f m, Heap.join_iff.mpr ⟨d, rfl⟩, rfl⟩
  intro z t
  obtain ⟨a, b⟩ := Finset.mem_sdiff.mp t
  have k := mem_supp_smul.mp (show z ∈ supp (π • (x, v)) from a)
  have e : π (π⁻¹ z) = z := by simp
  rw [← e]
  exact g _ (Finset.mem_sdiff.mpr ⟨k, fun l => b ((f _ l).symm.trans e ▸ l)⟩)

theorem known_take {P : Fam 𝔸 X (Heap 𝔸)} {x : X} {B} (i : D.Grows E) (b : D.Binds E B)
    (h : D.Knows P) (p : B = supp (x, v) \ supp P) : E.Knows x ∧ E.Knows v := by
  apply (knows_pair ..).mp
  intro a l
  by_cases k : a ∈ supp P
  · exact i.1 (h k)
  exact (b (p.symm ▸ Finset.mem_sdiff.mpr ⟨l, k⟩)).1

omit [Infinite 𝔸] in
theorem fresh_has (s : State 𝔸) : Has (run false fresh) s := by
  obtain ⟨E, i⟩ := s.1.next
  obtain ⟨x, h⟩ := i.2.nonempty
  exact .inr ⟨false, (x, E, s.2), rfl, i, {x}, by simpa [Binds], rfl, rfl⟩

end SSA.HeapTest
