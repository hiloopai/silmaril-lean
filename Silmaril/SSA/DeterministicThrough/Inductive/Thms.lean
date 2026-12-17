module

public import Silmaril.SSA.DeterministicThrough.Thms
public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.EffRConv.Thms
import Silmaril.Proofs.SSA.DeterministicThrough.Inductive

/-! Neel Krishnaswami's §7.14 (T6) and §7.13 (C) for inductive determinacy. -/

public section

universe u

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {p : Part A W F}
  (hw : NomSepAlg.W1 A W) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

variable (hi : M.NoInvent) (hm : ∀ a, M.PersAct a) (h0 : ∀ a w, M.step a w ≠ some ∅)
  {c d : Tree (thrSigF A F S).R X}

include hw he hs hi hm h0

/-- (T6) Inductive determinacy gives conditional clean return and replay.
Only the code must be supported by the minimum reservation. -/
theorem DetThruDone.of_detR (hc : Supports (↑D : Set A) c) (det : V4b3f8f5b.SC.Pool.DetR M sem D c p) :
    DetThruDone M sem D c p :=
  DeterministicThroughProofs.DetThruDone.of_detR hw he hs hi hm h0 hc det

/-- (T6) Every autonomous completion of a supported inductively deterministic
thread replays all the observations, even with the endpoint left unspecified. -/
theorem DetThru.of_detR (hc : Supports (↑D : Set A) c) (det : V4b3f8f5b.SC.Pool.DetR M sem D c p) :
    DetThru M sem D c p :=
  DeterministicThroughProofs.DetThru.of_detR hw he hs hi hm h0 hc det

/-- (T6–T7) Reverse a refinement below inductive determinacy. It suffices
to exclude divergence at fitting quiet starts of the upper thread. -/
theorem reverse_of_inductive (le : LeRet M sem D c d p) (det : V4b3f8f5b.SC.Pool.DetR M sem D d p)
    (nd : ∀ K g t T o, D ⊆ K → Start (Env.quiet A W F X) K T t p o g →
      Fits sem (Cfg.one T t d p o) g →
      ¬ (sys M sem (Env.quiet A W F X)).Div (K, Cfg.one T t d p o, g)) :
    LeRet M sem D d c p :=
  DeterministicThroughProofs.reverse_of_inductive hw he hs hi hm h0 le det nd

/-- Krishnaswami's exact (C) at any machine satisfying the stated laws.
Neither a collapse to one witness nor a composition hypothesis is needed. -/
theorem detConv_of_progress : V4b3f8f5b.SC.Pool.DetConv M sem :=
  DeterministicThroughProofs.detConv_of_progress hw he hs hi hm h0

end SSA.Pool

namespace SSA.SC.Pool.DetThru
export _root_.SSA.Pool.DetThru (of_detR)
end SSA.SC.Pool.DetThru

namespace SSA.SC.Pool.DetThruDone
export _root_.SSA.Pool.DetThruDone (of_detR)
end SSA.SC.Pool.DetThruDone

namespace SSA.SC.Pool
export _root_.SSA.Pool (reverse_of_inductive detConv_of_progress)
end SSA.SC.Pool
