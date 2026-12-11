module

public import Silmaril.Logic.HOL4.FromLem
public import Silmaril.Logic.Lem.Recursion.Lowering.Thms
public import Silmaril.Logic.Lem.ToIsabelle.Thms
public import Silmaril.Logic.Lem.ToIsabelle.Equations

/-! # Recursive clause equations in the HOL4 and Isabelle/HOL fragments -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion.Clause

open Core

variable {n k : Nat} {F : Fragment} {S : Signature n k}
  (i : Fin k) (c : Clause F S (S.dom i) (S.cod i))

open HOL4.FromLem in
/-- Bind the pattern variables and instantiate the group's type parameters. -/
def hol4Equation {O : HOL4.TypeOps} {H : HOL4.Signature O} {B : Library O}
    (L : Link B (target F S) H) (σ : Fin n → HOL4.Ty O 0) : HOL4.Sentence H :=
  (quantify c.ctx fun _ v =>
    .eq (translate L (c.lhs i) v) (translate L c.body.lower v)).subst σ

/-- Allocate both sides in one finite Isabelle/HOL signature. -/
def view : ToIsabelle.Frame (target F S) n :=
  ToIsabelle.pairFrame (c.lhs i) c.body.lower

theorem fits_lhs : (c.view i).Fits 0 (c.lhs i) :=
  ToIsabelle.fits_left (c.lhs i) c.body.lower

theorem fits_rhs : (c.view i).Fits (ToIsabelle.frame (c.lhs i)).count c.body.lower :=
  ToIsabelle.fits_right (c.lhs i) c.body.lower

/-- Close the object equality in Pure over all pattern variables. -/
def isabelleEquation : ToIsabelle.Judgment (target F S) :=
  let e := (c.fits_lhs i).equation (c.fits_rhs i)
  ⟨n, c.view i, e.val, e.property⟩

end Silmaril.Logic.Lem.Recursion.Clause

namespace Silmaril.Logic.Lem.Recursion.Group

open HOL4.FromLem

variable {n k : Nat} {F : Core.Fragment} {S : Signature n k}
  {O : HOL4.TypeOps} {H : HOL4.Signature O} {B : Library O}

def isabelleEquations (g : Group F S) : Set (ToIsabelle.Judgment (target F S)) :=
  {e | ∃ i, ∃ c ∈ (g.rules i).clauses, c.isabelleEquation i = e}

def hol4Equations (g : Group F S) (L : Link B (target F S) H) : Set (HOL4.Sentence H) :=
  {e | ∃ i, ∃ c ∈ (g.rules i).clauses, ∃ σ, c.hol4Equation i L σ = e}

end Silmaril.Logic.Lem.Recursion.Group
