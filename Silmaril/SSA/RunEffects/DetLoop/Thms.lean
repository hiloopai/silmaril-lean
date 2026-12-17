module

public import Silmaril.SSA.RunEffects.DetLoop.Feedback.Thms
public import Silmaril.SSA.RunEffects.DetLoop.Heap.Thms
public import Silmaril.SSA.RunEffects.DetSeq.Thms
public import Silmaril.SSA.KrishnaswamiEffectGen.Conc.EffOrderFix.Thms

/-!
# Deterministic feedback in the standard SC machine

Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Conc/EffOrderFix.lean`
at `85c8a51549491e30ec0193ed6b5333229ba071b8`, defines the law
`SSA.SC.DetLoop`. These independent Silmaril proofs (17 December
2026) discharge it for arbitrary invariant-preserving thread bodies.
See `docs/ssa/ssa-v2/comparisons/deterministic-feedback.md`.
-/

public section

namespace SSA.RunEffects.DetLoop

open Nom SepAlg Pool Designated.Ref Designated.SC.Std
open scoped Pointwise ProdAlg

variable {A X F : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A F]
  {sem : F → Set (Part A (Heap A) F)} {D : Finset A} {p : Part A (Heap A) F}

/-- The part's names cover all the addresses where a free is needed. -/
theorem clearHeap_supported (hp : supp p ⊆ D) : Supports (↑D : Set A) (clearHeap (X := X) p.1) :=
  clearHeap_support ((Heap.dom_subset_supp p.1).trans
    ((Finset.subset_union_left (s₂ := supp p.2)).trans (by rw [← supp_prod]; exact hp)))

/-- Every named start already knows the heap, even if the initial
reservation does not include the names of the part. -/
theorem clearHeap_releases : Releases (model A).Mt sem D (clearHeap (X := X) p.1) p :=
  fun _ _ _ _ _ _ _ _ st fit =>
    clearHeap_reach (st.known (Tree.thrF_supports (clearHeap_supported st.part))) fit

/-- Krishnaswami's exact feedback law, with no extra hypothesis on the
initial part, termination, observers or the names retained across rounds. -/
theorem standard : SSA.SC.DetLoop (thr A) :=
  fun {_ _} [_] [_] {_ _ _} hj hc valid det {_ _ _} sub ha inv =>
    dagger Heap.w1 (Model.mt_persAct SSA.Std.localActD16 Heap.w1) mt_equivariant mt_noInvent
      (thr A).sem_smul mt_not_blocked DetSeq.standard_replayable hj hc valid det
      sub ha inv (clearHeap_supported Finset.subset_union_right) (clearHeap_det _) clearHeap_releases

end SSA.RunEffects.DetLoop
