module

public import Silmaril.Logic.Lem.Indreln.Source.Syntax.Tree.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Syntax.Thms

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Syntax.Proofs
open Core Reconstruction.Expression
variable {w : Elaboration.World} {ps ls : List String} {m : Nat} {σ : Signature ps.length m}
  {c : Context w ps σ} {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode}
  {T : TypeModel} (M : Model w.frag) (δ : TyEnv ps.length) (h : Meaning (T := T) c δ)
  (X : Fact T σ δ → Bool) (ρ : Env δ Γ)

private theorem ordinary_value {a} (u : Derivation w c.visible ps ls Γ e a) :
    (u.mapForms Forms.left).denote M δ (interpret δ h X) ρ = u.denote M δ h ρ :=
  congrFun (u.denote_mapForms M δ Forms.left (interpret δ h X)) ρ

theorem tree_iff (p : Premise c ls Γ e) :
    p.tree.denote M δ (interpret δ h X) ρ = true ↔
      p.enabled M δ h ρ = true ∧ ∀ x ∈ p.children M δ h ρ, X x = true := by
  induction p with
  | test u =>
    have eq := ordinary_value M δ h X ρ u.tree
    exact (eq_iff_iff.mp (congrArg (· = true) eq)).trans (by simp [Premise.enabled, Premise.children])
  | call sp a =>
    have args := funext fun j => ordinary_value M δ h X ρ (a.args j).tree
    have eq : (Premise.call sp a).tree.denote M δ (interpret δ h X) ρ = X (a.fact M δ h ρ) :=
      congrArg (fun ys => X ⟨a.rel, ys⟩) args
    rw [eq]
    simp [Premise.enabled, Premise.children]
    rfl
  | both op ok p q l r =>
    change @Eq Bool (p.tree.denote M δ (interpret δ h X) ρ && q.tree.denote M δ (interpret δ h X) ρ) true ↔ _
    simp only [Bool.and_eq_true, Premise.enabled, Premise.children, List.forall_mem_append]
    exact (eq_iff_iff.mp (Bool.and_eq_true _ _)).trans ((and_congr l r).trans and_and_and_comm)
  | paren _ ih | block _ ih => exact ih

end Silmaril.Logic.Lem.Indreln.Source.Syntax.Proofs
