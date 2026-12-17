module

public import Silmaril.SSA.RunEffectRules.Derivation.Defs
public import Silmaril.SSA.Refinement.UniformDer.Base.Thms
public import Silmaril.SSA.RunCong.Choice.Thms
public import Silmaril.SSA.RunEffects.EffectRules.Thms

/-! Discharge the deterministic choice rule on a local upper region
using the original total-mode premise and §7 determinacy. -/

public section

namespace SSA.RunEffects.Judgment.Proofs

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
include he hi hw hl
variable (h0 : ∀ a w, I.mach.step a w ≠ some ∅)
include h0
variable {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} {δ : Fx}

omit he hi hw hl h0 in
/-- Once the upper term promises nonblocking, only autonomous divergence
remains to be checked. Arbitrarily many marked moves are allowed. -/
theorem progress_iff (eff : Reserved.CEffReg L r P δ) (nb : δ.nb) :
    OpenTotal r P ↔ NoAutonomousDivergence r P := by
  constructor
  · intro total γ q mem E _ D a t H o hg hp start stop fit b
    exact (total γ q mem D hg hp E D a t H o trivial (Finset.Subset.refl D) start stop fit b).1
  · intro bound γ q mem D hg hp E _ K a t H o _ incl start stop fit b
    have avoid := Reserved.NbR.iff_nb.mp (eff .nb nb γ q mem D hg hp).2
    exact ⟨bound γ q mem E K a t H o (hg.trans incl) (hp.trans incl) start stop fit b,
      avoid E K a t H o incl start stop fit Refinement.Observations.dead rfl b⟩

/-- A local region's total-mode typing suffices at all named starts. -/
theorem local_total (loc : r.Local) (v : (scTot T).ValidReg L r P) : OpenTotal r P := by
  intro γ q a D hd hp
  obtain ⟨m, O, h⟩ : ∃ m O, q.2.Allows m O := by
    cases q.2 with
    | none => exact ⟨⊤, ∅, Or.inl rfl⟩
    | obs m O => exact ⟨m, O, Or.inr rfl⟩
  have safe : SafeAtT L γ D (r.den γ) q m O := v γ q a D hd hp m O h
  rw [Refinement.UniformDer.lift_local (CTm.den_local_reg hl hw r loc γ)] at safe ⊢
  exact Refinement.DeterministicPools.total_of_typed hw
    ⟨fun _ => True, trivial, fun _ a _ _ _ => ⟨Model.mt_persAct hl hw a, fun _ => trivial⟩⟩
    (Model.mt_equivariant he) (Model.mt_noInvent hi hw) (Model.mt_not_blocked h0) safe

/-- The two nonblocking premises of the syntax are unnecessary under
this sufficient condition. Equality uses validity on runs on both sides. -/
theorem choice_det (absorb : PoolRelRuns.Reg L (CTm.choice r r') r' P)
    (upper : Reserved.Reg .tot L r' P δ) (det : δ.det) (progress : r'.Local ∨ OpenTotal r' P) :
    PoolRelRuns.Reg L r r' P := by
  obtain ⟨v, v', le⟩ := (ceqReg_pool_runs_le_iff' he hi hw h0 hl).mp absorb
  have total := progress.elim (fun loc => local_total he hi hw hl h0 loc upper.1) id
  have rev := Reserved.reverse he hi hw hl h0 le upper.2 det total
  exact (ceqReg_pool_runs_iff_le he hi hw h0 hl).mpr
    ⟨absorb, (ceqReg_pool_runs_le_iff' he hi hw h0 hl).mpr ⟨v', v, rev⟩⟩

end SSA.RunEffects.Judgment.Proofs
