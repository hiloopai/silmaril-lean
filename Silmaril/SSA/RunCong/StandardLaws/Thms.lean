module

public import Silmaril.SSA.RunCong.StandardLaws.Start.Thms
public import Silmaril.SSA.KrishnaswamiSoundRuns.Std.SoundRunsOrder.Thms
import Silmaril.Proofs.SSA.RunCong.StandardLaws.Agreement

/-!
Heap and observation equations for Neel Krishnaswami's SC equality on runs.
Independent Silmaril proofs, 17 December 2026, for the law premises of
*ssa-v2*, SC/Conc/EqPoolRunsLaw at 3e4adae7.
-/

public section

namespace SSA.Designated.SC

open SSA.Designated.Ref Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {I : Model 𝔸 𝒟 W}
  {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg} {P : CAssn T Γ}

/-- Forget the typed post but retain both run comparisons, including nonfault
validity and reachable joint deadlock. -/
theorem PoolRelRuns.Reg.equivRet (h : PoolRelRuns.Reg L s s' P) :
    ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      Pool.EquivRet I.Mt T.sem D (s.den γ) (s'.den γ) q.1 :=
  fun γ q hq D hγ hp => (h γ q hq D hγ hp).2.2

/-- It suffices to test agreement of base prefixes at fitting parts. Both
complete regions must be valid on runs with the given label post. -/
theorem AgreeAtRuns.ceqReg_of_fitting
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (h : AgreeAtRuns s s' (fitting P))
    (hv : (scRuns T).ValidReg L s P) (hv' : (scRuns T).ValidReg L s' P) :
    PoolRelRuns.Reg L s s' P :=
  PoolRelRuns.Reg.fitting_iff.mp (h.ceqReg hE hI hW hnb
    (fun γ q hq => hv γ q hq.1) (fun γ q hq => hv' γ q hq.1))

/-- The observation prefix, with its witness discarded, agrees with returning
unit whenever the prefix is run-valid at a fitting part. -/
theorem agreeAtRuns_observeDiscard_fitting (hW : NomSepAlg.W1 𝔸 W)
    {A : S.Ty} (F : Assn I.toInterpretation (A :: Γ)) (r : CTm T Γ ξ l .reg) :
    AgreeAtRuns (.observe A F r.wkG) r (fitting P) :=
  StandardLaws.observeDiscard hW F r

/-- Discard an unused observation in an arbitrary designated model. The two
run typings suffice under the machine laws of the first-segment bridge. -/
theorem ceqReg_observeDiscard_runs
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    {A : S.Ty} (F : Assn I.toInterpretation (A :: Γ)) (r : CTm T Γ ξ l .reg)
    (hv : (scRuns T).ValidReg L (.observe A F r.wkG) P) (hv' : (scRuns T).ValidReg L r P) :
    PoolRelRuns.Reg L (.observe A F r.wkG) r P :=
  (agreeAtRuns_observeDiscard_fitting hW F r).ceqReg_of_fitting hE hI hW hnb hv hv'

end SSA.Designated.SC

namespace SSA.Designated.SC.Std

open SSA.Std SSA.Designated.Ref
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k} {s s' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}

/-- First-segment agreement for all eleven constructors of the standard
heap and choice signature, restricted to fitting parts. -/
theorem agreeAtRuns_ax_fitting (h : ax 𝔸 L s s' P) : AgreeAtRuns s s' (fitting P) :=
  StandardLaws.heap h

/-- Soundness of the standard heap and choice equations at either flag.
There is no additional ownership premise for write-write. -/
theorem ceqReg_ax_runs (h : ax 𝔸 L s s' P)
    (hv : (scRuns (thr 𝔸)).ValidReg L s P) (hv' : (scRuns (thr 𝔸)).ValidReg L s' P) :
    CEqRegRuns (poolEqRuns 𝔸) L s s' P :=
  (agreeAtRuns_ax_fitting h).ceqReg_of_fitting equivariantD16 noInventD16 Heap.w1 not_blocked hv hv'

/-- The standard observe-discard law at either flag. Neither functionality
nor a witness for the family is an extra premise. -/
theorem ceqReg_observeDiscard_runs {A : sigD16.Ty}
    (F : Assn (model 𝔸).toInterpretation (A :: Γ)) (r : CTm (thr 𝔸) Γ ξ k .reg)
    (hv : (scRuns (thr 𝔸)).ValidReg L (.observe A F r.wkG) P)
    (hv' : (scRuns (thr 𝔸)).ValidReg L r P) :
    CEqRegRuns (poolEqRuns 𝔸) L (.observe A F r.wkG) r P :=
  SC.ceqReg_observeDiscard_runs equivariantD16 noInventD16 Heap.w1 not_blocked F r hv hv'

end SSA.Designated.SC.Std
