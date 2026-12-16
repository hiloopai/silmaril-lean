module

public import Silmaril.SSA.KrishnaswamiErasure.RA.Atomic.StageRel.Thms

/-! Result-dependent frames for Neel Krishnaswami's *ssa-v2* atomic
stage, `notes/concurrent/ra/cas.md` §8.2 (8). -/

@[expose] public section
namespace SSA.CASStage

open Nom SepAlg RAV.Atomic Designated.RAV.Atomic
open Designated.Ref (ThrModel CAssn)
open scoped Pointwise ProdAlg

variable {A Fam : Type} [DecidableEq A] [Infinite A] [Nominal A Fam]
    {N : sig.ThrDes} {T : ThrModel (interp A Fam) N} {Γ : Ctx sig}

/-- The caller retains F on mismatch and G on success. -/
noncomputable def rest (F G : CAssn T Γ) : CAssn T (trg .cas :: Γ) where
  sat γ := match γ.2 with
    | .inl _ => F.sat γ.1
    | .inr _ => G.sat γ.1
  smul_mem π γ p hp := by
    obtain ⟨δ, y | u⟩ := γ
    · exact F.smul_mem π δ p hp
    · exact G.smul_mem π δ p hp

/-- Specialize a result-dependent assertion to CAS success. -/
noncomputable def hit (P : CAssn T (trg .cas :: Γ)) : CAssn T Γ where
  sat γ := P.sat (γ, Sum.inr PUnit.unit)
  smul_mem π γ p hp := P.smul_mem π (γ, Sum.inr PUnit.unit) p hp

end SSA.CASStage
