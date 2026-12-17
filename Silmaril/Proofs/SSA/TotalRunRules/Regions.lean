module

public import Silmaril.SSA.TotalRunRules.Regions.Defs
public import Silmaril.SSA.TotalRunRules.Progress.Thms
public import Silmaril.SSA.RunCong.Choice.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.EqPoolRunsLaw.Thms

/-! Weaker total premises for Neel Krishnaswami's equations, total-runs.md §6 (P3). -/

public section

namespace SSA.TotalRunRules.Proofs

open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
  {P : CAssn T Γ} {r d : CTm T Γ ξ l .reg}

open RunEffects.Judgment (NoAutonomousDivergence)

/-- Match the published typed progress test, including the larger start reservations. -/
theorem noDivAt_iff : NoAutonomousDivergence r P ↔
    ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset A, supp γ ⊆ D → supp q.1 ⊆ D →
      NoDivAt I.Mt T.sem (fun _ => ∅) D (r.den γ) q.1 := by
  constructor
  · intro h γ q hq D g k E _ H a t M o sub
    exact h γ q hq E H a t M o (g.trans sub) (k.trans sub)
  · intro h γ q hq E _ D a t M o g k
    exact h γ q hq D g k E D a t M o subset_rfl

/-- An original total typing entails the proposed premise. -/
theorem of_total (v : CValidRegT L r P) : NoAutonomousDivergence r P := by
  apply noDivAt_iff.2
  intro γ q hq D hg hk
  obtain ⟨m, O, ha⟩ := SSA.Ref.exists_allows q.2
  exact NoDivAt.of_total (v γ q hq D hg hk m O ha)

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 A W)
  (hl : ∀ a, I.mach.LocalAct a)

include he hi hw hl

/-- Absorption supplies both typings. Only the upper branch needs a deterministic
promise and progress. Neither branch needs a nonblocking tag. -/
theorem detReg (h0 : ∀ a w, I.mach.step a w ≠ some ∅) {δ : Fx}
    (effect : V4b3f8f5b.SC.CEffRegR L d P δ) (tag : δ.has .det) (nd : RegQuiet d P)
    (eq : PoolRelRuns.Reg L (CTm.choice r d) d P) : PoolRelRuns.Reg L r d P := by
  obtain ⟨vr, vd, le⟩ := (ceqReg_pool_runs_le_iff' he hi hw h0 hl).1 eq
  intro γ q hq D g k
  refine ⟨Pool.ValidRuns.names hw (vr γ q hq D g k), Pool.ValidRuns.names hw (vd γ q hq D g k), ?_⟩
  exact det hw (Model.mt_equivariant he) (Model.mt_noInvent hi hw) (Model.mt_persAct hl hw)
    T.sem_smul (Model.mt_not_blocked h0) (le γ q hq D g k) (effect .det tag γ q hq D g k).2
    (nd γ q hq D g k)

/-- Drop a read-only prefix at the actual typed post of the two endpoints.
Its own post can be arbitrary. -/
theorem discardReg {U : S.Ty} {c : CTm T Γ ξ (.arr U) .reg} {H : LTyR T.parts Γ (.arr U)}
    {δ : Fx} (effect : V4b3f8f5b.SC.CEffRegR H c P δ) (tag : δ.has .ro) (nd : RegQuiet c P)
    (v : (scRuns T).ValidReg L (.slet (.lam r.wk) c) P) (v' : (scRuns T).ValidReg L r P) :
    PoolRelRuns.Reg L (.slet (.lam r.wk) c) r P := by
  intro γ q hq D g k
  have a := v γ q hq D g k
  have b := v' γ q hq D g k
  refine ⟨Pool.ValidRuns.names hw a, Pool.ValidRuns.names hw b, ?_⟩
  rw [den_seq_wk] at a ⊢
  exact discard hw (Model.mt_equivariant he) (Model.mt_noInvent hi hw) (Model.mt_persAct hl hw)
    T.sem_smul (effect .ro tag γ q hq D g k).2 (nd γ q hq D g k)
    (SSA.Ref.validRuns_any a) (SSA.Ref.validRuns_any b)

end SSA.TotalRunRules.Proofs
