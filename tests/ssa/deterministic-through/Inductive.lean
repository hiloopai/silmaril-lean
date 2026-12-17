module

import Silmaril.SSA.DeterministicThrough.Compatibility.Thms
import Silmaril.SSA.DeterministicThroughBind.Thms
import Silmaril.SSA.KrishnaswamiDetThru.Thms

/-! Exercise Neel Krishnaswami's exact (C) and his scheduler obstruction.
No heap model or single-witness composition law is assumed. -/

universe u

namespace SSA.Pool.ThroughInductionClient

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {p : Part A W F}
  (hw : NomSepAlg.W1 A W) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))
  (hi : M.NoInvent) (hm : ∀ a, M.PersAct a) (h0 : ∀ a w, M.step a w ≠ some ∅)

include hw he hs hi hm h0

example : V4b3f8f5b.SC.Pool.DetConv M sem :=
  SC.Pool.detConv_of_progress hw he hs hi hm h0

example {c d : Tree (thrSigF A F S).R X} (le : LeRet M sem D c d p)
    (det : V4b3f8f5b.SC.Pool.DetR M sem D d p)
    (nd : ∀ K g t T o, D ⊆ K → Start (Env.quiet A W F X) K T t p o g →
      Fits sem (Cfg.one T t d p o) g →
      ¬ (sys M sem (Env.quiet A W F X)).Div (K, Cfg.one T t d p o, g)) :
    DetThru M sem D d p ∧ EquivRet M sem D c d p :=
  ⟨(V54a6cc9d.SC.Pool.DetThru.of_inductive hw he hs hi hm h0 le.valid'.sup det).thru,
    le, SC.Pool.reverse_of_inductive hw he hs hi hm h0 le det nd⟩

-- If a fitting start exists, the two results of the scheduler's choice
-- distinguish it from every supported inductively deterministic thread.
example (sched : M.Sched) (start : HasStart S (S.R sched.ch) sem D p)
    (support : Supports (↑D : Set A) (Tree.thrF (𝔸 := A) (Fml := F) (Tree.op sched.ch))) :
    ¬ V4b3f8f5b.SC.Pool.DetR M sem D (Tree.thrF (Tree.op sched.ch)) p := by
  intro det
  have through := SC.Pool.DetThruDone.of_detR hw he hs hi hm h0 support det
  exact V54a6cc9d.Machine.Sched.not_detThru sched hw he hi hs h0 start
    (V54a6cc9d.SC.Pool.DetThru.iff_done.mpr through)

end SSA.Pool.ThroughInductionClient

namespace SSA.DeterministicThroughBind.Lock

-- The historical condition is strictly weaker even on the SC heap.
example (ℓ : ℕ) (D : Finset ℕ) (hl : ℓ ∈ D) :
    Pool.DetThru (Ref.ModelD16.Mt (Std.modelD16 ℕ)) Std.Fml.sem D (first ℓ ()) (whole ℓ) ∧
    ¬ V54a6cc9d.SC.Pool.DetThru (Ref.ModelD16.Mt (Std.modelD16 ℕ)) Std.Fml.sem D (first ℓ ()) (whole ℓ) :=
  ⟨first_through, fun h => first_not_done hl (V54a6cc9d.SC.Pool.DetThru.iff_done.mp h)⟩

end SSA.DeterministicThroughBind.Lock
