module

public import Silmaril.SSA.HeapWeakening.Example.Defs
import Silmaril.SSA.RuleCorrespondence.Heap

/-! The ordinary action post admits a reply at the old address. At
that reply the first observation faults. At a fresh reply its offered
cell can have yet another key. -/

public section
namespace SSA.HeapWeakening.Example.Proofs
open Ref Nom SSA.Std BaseStructure Standard BasePreservation Escape AllocationCongruence ObservationRelay SepAlg
open scoped ProdAlg

variable (N : Type) [DecidableEq N] [Infinite N]

private theorem atCell (γ : (model N).env [Addr]) (y : N) : Heap.single y (.num 0) ∈ (cell N).sat (γ, y) := by
  change Heap.single y (.num 0) = Heap.single y ((model N).val (numT 0) γ)
  rw [val_numT]

theorem isolated (γ : (model N).env [Addr]) : IsolatedCell.Hidden (code N).Q γ := by
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) γ)
  refine ⟨y, (), _, hy, atCell N γ y, IsolatedCell.isolated_iff.mpr ⟨by simp, ?_, ?_⟩⟩
  · change y ∉ supp (𝔸 := N) (PUnit.unit : PUnit.{1})
    rw [supp_punit]
    exact Finset.notMem_empty _
  · intro b hb
    simp [Heap.single_val, hb]

theorem no_raw {K : LTyR (model N) [Addr, Addr] Blocks} {s : RTm (model N) [Addr, Addr] Blocks .reg} :
    ¬ WithHeap (.eqReg K (guard N) s (cell N)) := by
  intro e
  let x := Classical.choice (inferInstance : Nonempty N)
  let γ : (model N).env [Addr] := ((), x)
  let δ : (model N).env [Addr, Addr] := (γ, x)
  let w := Heap.single x (.num 0)
  have empty : observeSet ((offer N).fam δ) w = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨u, f, p, _, ⟨h, _⟩, _⟩
    change Disjoint (supp (𝔸 := N) x) (supp γ) at h
    rw [show supp (𝔸 := N) γ = _ from supp_cons (I := model N) (Γ := []) (A := Addr) () x,
      supp_name, Finset.disjoint_singleton_left] at h
    exact h (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  apply ((RuleCorrespondence.base_sound e).1.typ δ w (atCell N γ x) _ _ (join_emp w)).1
  let a : (model N).sig.Act := ⟨.inr (.observe .unit), (offer N).fam δ⟩
  refine ⟨_, _, a, ?_, .refl _ _, ?_, ?_⟩
  rotate_left
  · rw [guard, RTm.den, Tree.node_eq_bind]
    rfl
  · change orFault (observeSet ((offer N).fam δ) w) = none
    rw [orFault, ite_eq_left empty]

private theorem notOwned : ¬ Footprints.Owned ((offer N).ren (Ren.wk (A := .unit)).lift.lift) := by
  intro h
  let d := Classical.choice (inferInstance : Nonempty N)
  let γ : (model N).env [Addr] := ((), d)
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) γ)
  let δ : (model N).env [.unit, Addr, .unit, Addr] := (((γ, ()), x), ())
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) δ ∪ supp γ)
  have hw : Heap.single y (.num 0) ∈ ((offer N).ren (Ren.wk (A := .unit)).lift.lift).sat δ := by
    simp only [δ, Assn.ren, Assn.map]
    refine ⟨?_, (freshExit_iff (A := .unit) (Q := (cell N).wk) γ () _).mpr
      ⟨y, fun a => hy (Finset.mem_union_right _ a), atCell N γ y⟩⟩
    change Disjoint (supp (𝔸 := N) x) (supp γ)
    rwa [supp_name, Finset.disjoint_singleton_left]
  exact hy (Finset.mem_union_left _ (h δ _ hw (Heap.dom_subset_supp _ (by simp))))

theorem stopped : ¬ Ready (code N) (relay false (code N).c) := by
  have fail {nb} (h : ProtectedNames.Relayed nb (relay false (code N).c)) : False := by
    rcases h.2.1.2.1 with p | j
    · exact notOwned N p
    · cases j
  exact fun h => h.elim fail (fun k => fail k.1)

theorem not_path (d n : ℕ) : ¬ HeapTypicality.Observed.Path .unit d n (code N).c := by
  intro h
  cases h

end SSA.HeapWeakening.Example.Proofs
