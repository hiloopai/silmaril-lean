module

public import Silmaril.Proofs.SSA.RestrictiveExits.Total.Separation
public import Silmaril.Proofs.SSA.RestrictiveExits.Total.Endpoints

/-! A sharp grade criterion when the two equality-based effect rules are omitted. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Total.Proofs

open _root_.SSA _root_.SSA.Ref
open scoped ProdAlg
open Witness (sig Action)

variable {T : ThrModel model} {E : CEffAlg T}

private theorem at_unit {Γ : Ctx sig} (v : Tm sig .pure Γ .unit)
    (h : E.pred .ro (E.act .read v)) : E.pred .ro (readGrade E) := by
  let σ : Subst (S := sig) [] Γ := fun _ x => by cases x
  apply (E.pred_subst .ro σ (readGrade E)).mp
  rw [readGrade, E.subst_act]
  apply E.pred_le .ro .top _ _ (E.act_congr .top .read _ v ?_) h
  intro γ _
  exact @Subsingleton.elim PUnit _ _ _

theorem necessary {E : CEffAlg outer} {μ : Mode}
    (h : TypedOn specs E (noAx outer) CRule.NoEqEffect μ (tight outer) direct (input outer) ∨
         TypedOn specs E (noAx outer) CRule.NoEqEffect μ (tight outer) bound (input outer)) :
    E.pred .ro (readGrade E) := by
  by_contra no
  have ok : RespectsRO specs E .read := fun v hv => (no (at_unit v hv)).elim
  apply separate false E
  rcases h with h|h
  · exact lift_graded calculation CRule.NoEqEffect.not_or ⟨ok, trivial⟩ h
  · have eq := lift_graded (b := false) (ConcurrentSyntax.LabOn.symm (by decide) calculation)
      CRule.NoEqEffect.not_or ⟨ok, trivial, trivial⟩ h
    exact CDer.symmReg eq

end Silmaril.SSA.RestrictiveExits.Total.Proofs
