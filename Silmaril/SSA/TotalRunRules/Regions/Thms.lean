module

public import Silmaril.SSA.TotalRunRules.Regions.Defs
public import Silmaril.SSA.TotalRunRules.Progress.Thms
public import Silmaril.SSA.RunCong.Choice.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.EqPoolRunsLaw.Thms
import Silmaril.Proofs.SSA.TotalRunRules.Regions

/-! Weaker total premises for Neel Krishnaswami's equations, total-runs.md §6 (P3). -/

public section

namespace SSA.TotalRunRules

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
      NoDivAt I.Mt T.sem (fun _ => ∅) D (r.den γ) q.1 :=
  Proofs.noDivAt_iff (r := r)

/-- Specialize the full test to initial quiet states. -/
theorem regQuiet (nd : NoAutonomousDivergence r P) : RegQuiet r P :=
  fun γ q hq D g k => (noDivAt_iff.1 nd γ q hq D g k).quiet

/-- Progress descends along the pointwise run order. -/
theorem of_le (nd : NoAutonomousDivergence d P) (le : RunEffects.RegLe r d P) :
    NoAutonomousDivergence r P :=
  noDivAt_iff.2 fun γ q hq D g k => (noDivAt_iff.1 nd γ q hq D g k).of_le (le γ q hq D g k)

/-- An original total typing entails the proposed premise. -/
theorem of_total (v : CValidRegT L r P) : NoAutonomousDivergence r P :=
  Proofs.of_total v

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 A W)
  (hl : ∀ a, I.mach.LocalAct a)

include he hi hw hl

/-- Absorption supplies both typings. Only the upper branch needs a deterministic
promise and progress. Neither branch needs a nonblocking tag. -/
theorem detReg (h0 : ∀ a w, I.mach.step a w ≠ some ∅) {δ : Fx}
    (effect : V4b3f8f5b.SC.CEffRegR L d P δ) (tag : δ.has .det) (nd : RegQuiet d P)
    (eq : PoolRelRuns.Reg L (CTm.choice r d) d P) : PoolRelRuns.Reg L r d P :=
  Proofs.detReg he hi hw hl h0 effect tag nd eq

/-- Drop a read-only prefix at the actual typed post of the two endpoints.
Its own post can be arbitrary. -/
theorem discardReg {U : S.Ty} {c : CTm T Γ ξ (.arr U) .reg} {H : LTyR T.parts Γ (.arr U)}
    {δ : Fx} (effect : V4b3f8f5b.SC.CEffRegR H c P δ) (tag : δ.has .ro) (nd : RegQuiet c P)
    (v : (scRuns T).ValidReg L (.slet (.lam r.wk) c) P) (v' : (scRuns T).ValidReg L r P) :
    PoolRelRuns.Reg L (.slet (.lam r.wk) c) r P :=
  Proofs.discardReg he hi hw hl effect tag nd v v'

end SSA.TotalRunRules
