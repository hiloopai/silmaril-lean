module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.EffRConv.Defs
public import Silmaril.SSA.KrishnaswamiPoolRunsRo.Thread.EffRConv.Thms
import Silmaril.Proofs.SSA.KrishnaswamiClosedRuns.Thread.EffRConv

/-!
# The converse below a single deterministic witness

Neel Krishnaswami states (C) in *ssa-v2*, invariant safety §7.13 at
`990f4482dfe327f5a27021e26ae4f34469b577f9`. Silmaril proofs, 17 December 2026.
The return and bottom converses retain their original import and names.
-/

public section

namespace SSA.V4b3f8f5b.SC.Pool.DetConv

open Nom SepAlg
open _root_.SSA.Pool hiding DetR
open scoped ProdAlg

universe u

variable {A W F : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (he : M.Equivariant)
  (hi : M.NoInvent) (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))
  (h0 : ∀ a w, M.step a w ≠ some ∅)

include hw hm he hi hs h0

/-- Reversal below a single deterministic witness. Only fitting stationary
starts of the upper thread must exclude autonomous divergence. There is
no support premise on the input part and fitting starts need not exist. -/
theorem reverse_of_quiet {X : Type u} [Nominal A X] {D : Finset A}
    {c d : Tree (thrSigF A F S).R X} {p : Part A W F}
    (le : LeRet M sem D c d p) (det : SSA.Pool.DetR M sem D d p)
    (nd : ∀ K g t T o, D ⊆ K → Start (Env.quiet A W F X) K T t p o g →
      Fits sem (Cfg.one T t d p o) g →
      ¬ (sys M sem (Env.quiet A W F X)).Div (K, Cfg.one T t d p o, g)) :
    LeRet M sem D d c p :=
  ConverseProofs.reverse_of_quiet hw hm he hi hs h0 le det nd

/-- Krishnaswami's exact converse follows if inductive determinacy gives
a single witness at supported inputs. -/
theorem of_single
    (single : ∀ {X : Type u} [Nominal A X] {D : Finset A} {c : Tree (thrSigF A F S).R X}
      {p : Part A W F}, supp p ⊆ D → DetR M sem D c p → SSA.Pool.DetR M sem D c p) :
    DetConv M sem :=
  fun hp le det nd => reverse_of_quiet hw hm he hi hs h0 le (single hp det)
    (fun K g t T o dk _ _ => nd _ K T t o g dk)

end SSA.V4b3f8f5b.SC.Pool.DetConv
