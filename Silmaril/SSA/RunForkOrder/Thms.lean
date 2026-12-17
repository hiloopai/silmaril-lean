module

public import Silmaril.SSA.RunForkOrder.Regions.Thms
public import Silmaril.SSA.KrishnaswamiPoolRunsLaw.Conc.EqPoolRunsLaw.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.Eff.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.ModelBlock.Thms
import Silmaril.Proofs.SSA.RunForkOrder.Laws

/-!
# SC fork laws on runs

Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Conc/EqPoolRunsLaw.lean`.
Independent proofs of his fork premises at `3e4adae77` and `09a15d4c`.
See `docs/ssa/ssa-v2/comparisons/run-fork-order.md` for the contracts and client.
-/

public section

namespace SSA.RunForkOrder

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC Nom SepAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W} {T : ThrModel I.toInterpretation N}

/-- All three fork laws with Krishnaswami's exact run-order premises.
Only the safety component of each total judgment is needed. -/
theorem forkLaws (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 A W)
    (hl : ∀ a, I.mach.LocalAct a) (h0 : ∀ a w, I.mach.step a w ≠ some ∅)
    {𝓔 : CEffAlg T} : SSA.Ref.PoolForkLawsRuns T 𝓔 :=
  Proofs.forkLaws he hi hw hl h0

/-- On the standard heap no model or program hypotheses are needed to construct the laws. -/
theorem stdForkLaws : SSA.Ref.PoolForkLawsRuns (Designated.SC.Std.thr A) (Designated.SC.Std.eff A) :=
  forkLaws SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16
    Designated.SC.Std.not_blocked

end SSA.RunForkOrder
