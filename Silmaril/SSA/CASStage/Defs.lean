module

public import Silmaril.SSA.KrishnaswamiStageClauses.RA.Atomic.StageAlloc.Thms

/-! Result-dependent frames for Neel Krishnaswami's *ssa-v2* atomic
stage, `notes/concurrent/ra/cas.md` §8.2 (8). -/

@[expose] public section
namespace SSA.CASStage

open Nom SepAlg RAV.Atomic Designated.RAV.Atomic
open Designated.Ref (ThrModel OpSpec CAssn)
open scoped Pointwise ProdAlg

/-- Reconstruct the compared value from the result of a strong CAS. -/
def observed {A : Type} (expected : Val A) : Val A ⊕ PUnit.{1} → Val A
  | .inl x => x
  | .inr _ => expected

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

/-- The protocol resource for the value to be allocated. This assertion
is over the input context, before a fresh location has been chosen. -/
noncomputable def allocReserve (a : (allocAtSpec T app ha).AnnIn Γ)
    (v : Tm sig .pure Γ (src .allocAt)) : CAssn T Γ where
  sat γ := famE T app (a.at γ) ((interp A Fam).val v γ)
  smul_mem π γ p hp := by
    rw [a.at_smul, (interp A Fam).val_smul]
    exact famE_smul ha π hp

/-- The protocol resource for the desired value of an exchange. -/
noncomputable def xchgReserve (a : (xchgSpec T app ha).AnnIn Γ)
    (v : Tm sig .pure Γ (src .xchg)) : CAssn T Γ where
  sat γ := famE T app (a.at γ).fam ((interp A Fam).val v γ).2
  smul_mem π γ p hp := by
    rw [a.at_smul, (interp A Fam).val_smul]
    exact famE_smul ha π hp

variable (a : (casSpec T app ha).AnnIn Γ) (v : Tm sig .pure Γ (src .cas))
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

/-- Retain the pure fact that the resource taken on success was satisfiable. -/
noncomputable def learn : CAssn T Γ := G.and (hit (OpSpec.takeAt a v e)).ceil

/-- Result assertion with a pure fact on both branches of CAS. -/
noncomputable def readback : CAssn T (trg .cas :: Γ) :=
  (OpSpec.postAt a v e).star (rest F (learn a v e G))

end SSA.CASStage
