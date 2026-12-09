module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Equalization.Example.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Equalization.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Recursive.Subtype.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortEqualizationExample

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.EqualizationExample

open Iris Lifetime

variable {GF : BundledGFunctors} [TypeG GF]

/-- The call selects the outer parent and the child actually allocated by
Newlft. Its declared reverse edge is supplied by F-equalize. The return
contract receives the box at the actual result and the unchanged frame. -/
theorem program_valid : program.Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.EqualizationExample.program_valid

/-- The selected lifetimes produce the reverse declaration and the two
generated call-to-parent obligations for the borrowed argument and result. -/
theorem call_required_edges (env : Env GF ChildScope) (fresh : Lft) :
    ((signature.subst Substitution.weakenLft).interp env (site.selected.map env.resolveLft)).external fresh =
      required.interp (env.extend (s := .lft) fresh) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.EqualizationExample.expected_edges env fresh

/-- The direct local parent entry and the call's generated fresh edge
do not justify the declared reverse edge in the source inclusion judgment. -/
theorem call_requirements_before_equalization_rejected :
    ¬ ∀ edge ∈ required, LifetimeIncl (callEdges []) localsBeforeEqualization edge.1 edge.2 :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.EqualizationExample.call_requirements_before_equalization_rejected

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.EqualizationExample
