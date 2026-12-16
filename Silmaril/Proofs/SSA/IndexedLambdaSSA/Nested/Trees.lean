module

public import Silmaril.SSA.IndexedLambdaSSA.Nested.Trees
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested.Expansion

/-! # Instantiating the switch and CFG comparison on weak trees -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested

open Silmaril.SSA.IndexedLambdaSSA Silmaril.SSA.IndexedLambdaSSA.Nested Silmaril.Isotope
open LambdaSSA.Semantics (Env)
open Silmaril.Elgot.ITree

universe u v w
variable {Φ : Type u} {α : Type v} {F : Type w → Type w} {p : Profile}
  (h : LambdaSSA.Semantics.Interaction.Primitive F Φ α) (env : Env α)

private theorem tree_term (a : LambdaSSA.Tm Φ) :
    term (trees h) env a = LambdaSSA.Semantics.Interaction.term h env a := by
  induction a generalizing env <;>
    simp_all only [term, LambdaSSA.Semantics.Interaction.term] <;> rfl

private theorem tree_code (r : LambdaSSA.Region Φ) :
    code (trees h) env r = LambdaSSA.Semantics.Interaction.region h env r := by
  induction r generalizing env <;>
    simp_all only [code, LambdaSSA.Semantics.Interaction.region, tree_term] <;> rfl

private theorem emptyStep (a : LambdaSSA.Tm Φ) :
    code (trees h) env (.cfg (.br 0 (.abort a)) 1 (fun _ => .br 0 .unit)) =
      (trees h).thenDo (term (trees h) env a) fun _ => (trees h).stuck := by
  simp only [code, term, trees, bind_assoc, diverge_bind]

theorem expr_tree (a : Expr p Φ) :
    (trees h).expr env a = LambdaSSA.Semantics.Interaction.term h env a.expand :=
  (term_expand (trees h) (fun x f => pure_bind x f) a).symm.trans (tree_term h env _)

theorem region_tree (r : Region p Φ) :
    (trees h).region env r = LambdaSSA.Semantics.Interaction.region h env r.expand :=
  (code_expand (trees h) (fun x f => pure_bind x f) (emptyStep h) r).symm.trans (tree_code h env _)

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested
