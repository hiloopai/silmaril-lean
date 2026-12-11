module

public import Silmaril.Logic.Lem.Indreln.Source.Syntax.Tree.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Syntax.Thms
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Syntax.Tree.Denotation

/-! # Evaluating an entire positive premise in a candidate family -/

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Syntax
open Core Reconstruction.Expression
variable {w : Elaboration.World} {ps ls : List String} {m : Nat} {σ : Signature ps.length m}
  {c : Context w ps σ} {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} (p : Premise c ls Γ e)
  {T : TypeModel} (M : Model w.frag) (δ : TyEnv ps.length) (h : Meaning (T := T) c δ)
  (X : Fact T σ δ → Bool) (ρ : Env δ Γ)

/-- The complete expression has the same truth conditions as the
ordered tests and recursive demands. No primitive laws are needed. -/
theorem Premise.tree_iff :
    p.tree.denote M δ (interpret δ h X) ρ = true ↔
      p.enabled M δ h ρ = true ∧ ∀ x ∈ p.children M δ h ρ, X x = true :=
  Proofs.tree_iff M δ h X ρ p

/-- The emitted premise agrees on every candidate, including ones
that fail to satisfy the group. -/
theorem Premise.holds_iff (law : Laws M δ h) :
    p.tree.denote M δ (interpret δ h X) ρ = true ↔
      p.emit.holds M δ (fun i => {xs | X ⟨i, xs⟩ = true}) ρ := by
  rw [p.tree_iff, Indreln.Premise.supports_iff]
  simp only [p.supports_emit law, and_assoc, exists_and_left, exists_eq_left', Fact.holds, Set.mem_ofPred_eq]

end Silmaril.Logic.Lem.Indreln.Source.Syntax
