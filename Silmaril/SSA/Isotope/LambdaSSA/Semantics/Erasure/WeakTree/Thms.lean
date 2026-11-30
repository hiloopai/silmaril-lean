module

public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.Erasure.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Semantics.Erasure.WeakTree

public section

namespace Silmaril.Isotope.LambdaSSA.Semantics.Erasure

open Silmaril.Elgot.ITree (diverge)

universe u v w
variable {E : Type w → Type w} {Φ : Type v} {α : Type u}

/-- The weak-tree specialization of erased term evaluation. -/
theorem term_tree (raw : Interaction.Primitive E Φ α) (env : Env α) (t : Tm Φ) :
    term diverge raw env t = Interaction.term raw env t :=
  term_tree_proof raw env t

/-- The weak-tree specialization of erased region evaluation. -/
theorem region_tree (raw : Interaction.Primitive E Φ α) (env : Env α) (r : Region Φ) :
    region diverge diverge raw env r = Interaction.region raw env r :=
  region_tree_proof raw env r

end Silmaril.Isotope.LambdaSSA.Semantics.Erasure
