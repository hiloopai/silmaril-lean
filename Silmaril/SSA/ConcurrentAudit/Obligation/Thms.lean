module

public import Silmaril.SSA.OuterSoundness.Thms

import Silmaril.Proofs.SSA.ConcurrentAudit.Obligation

/-! New inversion and partial validity tests for Neel Krishnaswami's *ssa-v2*,
concurrent model §5.12 and Lean comparison §4 items 12–14.
See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.ConcurrentAudit

open Nom SepAlg Ref
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {W : Type} [NomSepAlg A W]
  {I : Model A S W} {T : ThrModel I} {Γ : Ctx S} {k : S.LTy} {L : LTyR T.parts Γ k}
  {E : CEffAlg T} {Sg : Specs I} {Ax : CAx T} {r : CTm T Γ k .reg} {μ : Mode}
  {P : CAssn T Γ} {ε : E.E Γ} {γ : I.env Γ} {q : LPart A W T.Fml}

/-- Every derivable acquire at an inhabited input needs an obligation token, in either mode. -/
theorem acquire_needs_obs {v : Tm S .pure Γ (.base T.lck)}
    (h : CDer Sg E Ax (.reg μ L (.acquire v r) P ε)) (mem : q ∈ P.sat γ) : q.2 ≠ Obs.none :=
  Proofs.acquire_needs_obs h mem

/-- The same necessity holds for release, including at a read-only invariant rule. -/
theorem release_needs_obs {v : Tm S .pure Γ (.base T.lck)}
    (h : CDer Sg E Ax (.reg μ L (.release v r) P ε)) (mem : q ∈ P.sat γ) : q.2 ≠ Obs.none :=
  Proofs.release_needs_obs h mem

/-- A total join also requires the token. -/
theorem total_join_needs_obs {v : Tm S .pure Γ (.base T.tid)}
    (h : CDer Sg E Ax (.reg .tot L (.join v r) P ε)) (mem : q ∈ P.sat γ) : q.2 ≠ Obs.none :=
  Proofs.total_join_needs_obs h mem

/-- Even semantic total validity cannot allow an acquire at every level, including zero. -/
theorem total_acquire_valid_needs_obs {v : Tm S .pure Γ (.base T.lck)}
    (h : CValidRegT L (.acquire v r) P) (mem : q ∈ P.sat γ) : q.2 ≠ Obs.none :=
  Proofs.total_acquire_valid_needs_obs h mem

/-- The same level-zero obstruction holds for semantic total validity of join. -/
theorem total_join_valid_needs_obs {v : Tm S .pure Γ (.base T.tid)}
    (h : CValidRegT L (.join v r) P) (mem : q ∈ P.sat γ) : q.2 ≠ Obs.none :=
  Proofs.total_join_valid_needs_obs h mem

open SSA.Std OuterSoundness DeterministicRule

variable {Δ : Ctx sig} (v : Tm sig .pure Δ (.base .lck)) (R : FmlIn (thr A) Δ)

/-- With only a whole lock, the standard acquire–release program satisfies
the pinned partial safety and effect clauses at the unrestricted exit. -/
theorem roundTrip_partial :
    CValidReg (unitExit (thr A) Δ) (roundTrip v) (lockA 1 one_pos (le_refl 1) v R) ∧
    CEffReg (effSem A) (unitExit (thr A) Δ) (roundTrip v) (lockA 1 one_pos (le_refl 1) v R) Fx.none :=
  Proofs.roundTrip_partial v R

/-- With the same bare-lock input, neither mode admits a derivation
of this program at any grade, provided there is an environment. -/
theorem roundTrip_not_typed (γ : (model A).env Δ) (ε : (eff A).E Δ) (μ : Mode) :
    ¬ CDer (specs A) (eff A) (ax A) (.reg μ (unitExit (thr A) Δ) (roundTrip v)
      (lockA 1 one_pos (le_refl 1) v R) ε) :=
  Proofs.roundTrip_not_typed v R γ ε μ

end SSA.ConcurrentAudit
