module

public import Silmaril.SSA.Krishnaswami.Ref.Assn.Thms
public meta import Lean.Elab.Term

/-!
# Resource lists for Neel Krishnaswami's native assertions and exits

These scoped quotations preserve the explicit resource grouping.
They work over sequential states and concurrent thread parts alike.
-/

public meta section

namespace Silmaril.SSA.BlockSyntax

open Lean _root_.SSA.Ref

/-- Empty means emp. A nonempty list combines assertions by separating
conjunction from the left, with no insertion of an implicit frame. -/
scoped macro "csl%" "{" ps:term,* "}" : term => do
  match ps.getElems.toList with
  | [] => `(Assn.emp)
  | p :: rest =>
    let first ← `(($p : Assn _ _))
    rest.foldlM (fun acc next => `(Assn.star $acc $next)) first

/-- At the single exit the result equals the supplied pure term and
the listed entry-context resources hold. The effect is explicit. -/
scoped macro "csl_return%" "[" effect:term "]" "{"
    &"returns" val:term ";" &"owns" ps:term,* "}" : term =>
  `(LTyR.arr _ (Assn.and (Assn.eqTop $val) (Assn.wk csl%{ $ps,* })) $effect)

end Silmaril.SSA.BlockSyntax
