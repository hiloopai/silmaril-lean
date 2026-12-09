module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Example.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortJumpExample

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.JumpExample

open Iris Iris.BI Lifetime Packed
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem open_jump_valid : jump.Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.JumpExample.open_jump_valid

theorem reordered_jump_valid : reorderedJump.Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.JumpExample.reordered_jump_valid

theorem closed_substitution_valid (k : Value) (κ : Lft) (l r : Location) :
    (reorderedJump.subst (closedSubstitution k κ l r)).Valid GF :=
  (reordered_jump_valid (GF := GF)).subst (closedSubstitution k κ l r)

/-- Instantiate the ambient type at bool and the two path roots at locations.
The transferred first resource is at the evaluated offset. The continuation
demands its two linear entries in the reverse order. -/
theorem instantiated_jump (k : Value) (κ : Lft) (l r : Location) :
    let env := exampleEnv (GF := GF) k κ l r;
    ⊢ typedBody [(κ, static)] [(κ, [])] [reordered.interp env] (source.interp env)
      (.app k.toExpr [.binOp .offset (.lit (.loc l)) (.lit (.int 2)), .lit (.loc r)]) :=
  (reordered_jump_valid (GF := GF)).instantiate (exampleEnv k κ l r)

theorem instantiated_demand (k : Value) (κ : Lft) (l r : Location) :
    (reordered.interp (exampleEnv (GF := GF) k κ l r)).inputs
        #v[.lit (.loc (l.shift 2)), .lit (.loc r)] =
      [.hasty (.lit (.loc r)) (allocation.interp (exampleEnv k κ l r)).ty.own,
       .hasty (.lit (.loc (l.shift 2))) (loan.interp (exampleEnv k κ l r)).ty.own] :=
  rfl

example (k : Value) (κ : Lft) (l r : Location) :
    evalPath (sourcePath.interp (exampleEnv (GF := GF) k κ l r)) =
      some (.lit (.loc (l.shift 2))) :=
  rfl

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.JumpExample
