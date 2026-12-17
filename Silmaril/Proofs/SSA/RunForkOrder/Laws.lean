module

public import Silmaril.SSA.RunForkOrder.Regions.Thms
public import Silmaril.SSA.KrishnaswamiPoolRunsLaw.Conc.EqPoolRunsLaw.Thms
import Silmaril.SSA.RunCong.ThreadLaws.Thms

/-! Independent discharge of Neel Krishnaswami's three SC fork laws on runs. -/

public section

namespace SSA.RunForkOrder.Proofs

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC Nom SepAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W} {T : ThrModel I.toInterpretation N}

theorem forkLaws (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 A W)
    (hl : ∀ a, I.mach.LocalAct a) (h0 : ∀ a w, I.mach.step a w ≠ some ∅)
    {𝓔 : CEffAlg T} : SSA.Ref.PoolForkLawsRuns T 𝓔 where
  forkJoin P Q c r hc := poolLaw_forkJoin_runs he hw P Q c r hc
  forkFirst P Q := fun d r hc hp hf ht v v' γ q hq D hg hn =>
    (RunForkOrder.forkFirst he hi hw hl h0 P Q d r hc hp hf ht.1 v v' γ q hq D hg hn).2.2
  forkPast P Q c := fun r hd ht v v' γ q hq D hg hn =>
    (RunForkOrder.forkPast he hi hw hl h0 P Q c r hd ht.1 v v' γ q hq D hg hn).2.2

end SSA.RunForkOrder.Proofs
