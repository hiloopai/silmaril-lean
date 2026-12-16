module

public import Silmaril.SSA.KrishnaswamiStageClauses.RA.Atomic.StageOps.Thms

/-! Result-dependent frames for Neel Krishnaswami's *ssa-v2* atomic
stage, `notes/concurrent/ra/cas.md` §8.2 (8). -/

@[expose] public section
namespace SSA.CASStage

open Nom SepAlg RAV.Atomic Designated.RAV.Atomic
open Designated.Ref (ThrModel OpSpec CAssn)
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

variable {app : Fam → Val A → T.Fml}
    {ha : ∀ (π : FinPerm A) (Q : Fam) (y : Val A), app (π • Q) (π • y) = π • app Q y}
    (a : (casSpec T app ha).AnnIn Γ) (v : Tm sig .pure Γ (src .cas))
    (e : Tm sig .pure Γ .unit) (F G : CAssn T Γ)

/-- An untagged entailment in the incoming context: F with Q(expected)
gives Q(desired) and G. -/
def Transfer : Prop :=
  (F.star (hit (OpSpec.takeAt a v e))).Entails ((hit (OpSpec.putAt a v e)).star G)

/-- To establish B for a CAS continuation, check all legal misses with the
incoming frame F, and the single hit with the new frame G. -/
def Branches (B : CAssn T (trg .cas :: Γ)) : Prop :=
  (∀ γ x, x ≠ ((interp A Fam).val v γ).2.1 → (T.sem (app (a.at γ).fam x)).Nonempty →
    ((OpSpec.preAt a v e).star F).sat γ ⊆ B.sat (γ, Sum.inl x)) ∧
  (∀ γ, ((OpSpec.preAt a v e).star G).sat γ ⊆ B.sat (γ, Sum.inr PUnit.unit))

end SSA.CASStage
