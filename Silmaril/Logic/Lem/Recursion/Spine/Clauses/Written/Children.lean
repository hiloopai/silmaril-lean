module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Defs

/-! # Lexical children of a pattern function -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Clauses.Written
open Reconstruction.Expression
variable {ps : List String}

def OrderedChildren (q : Site ps) {n : Nat} (qs : Fin n → Site ps) : Prop :=
  match q.node with
  | .cases none rows => rows.length = n ∧ ∀ (eq : rows.length = n) i, (qs (i.cast eq)).node = (rows.get i).2.val
  | _ => True

def ExposesRows (X : Forms ps) : Prop :=
  ∀ {q n} {qs : Fin n → Site ps}, X q qs → OrderedChildren q qs

end Silmaril.Logic.Lem.Recursion.Spine.Clauses.Written
