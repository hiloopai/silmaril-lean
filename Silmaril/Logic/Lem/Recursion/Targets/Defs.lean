module

public import Silmaril.Logic.HOL4.FromLem
public import Silmaril.Logic.Lem.Recursion.Lowering.Thms
public import Silmaril.Logic.Lem.ToIsabelle.Thms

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
  let l := ToIsabelle.frame (c.lhs i)
  let r := ToIsabelle.frame c.body.lower
  ⟨l.types ++ r.types, l.count + r.count, Fin.append l.ref r.ref, by
    intro j
    cases j using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
    · exact List.Subset.trans (l.covers _) (List.subset_append_left ..)
    · exact List.Subset.trans (r.covers _) (List.subset_append_right ..)⟩

theorem fits_lhs : (c.view i).Fits 0 (c.lhs i) where
  locals j := List.Subset.trans ((ToIsabelle.fits (c.lhs i)).locals j) (List.subset_append_left ..)
  body := List.Subset.trans (ToIsabelle.fits (c.lhs i)).body (List.subset_append_left ..)
  globals j hj := by
    obtain ⟨u, e, hu⟩ := (ToIsabelle.fits (c.lhs i)).globals j hj
    exact ⟨Fin.castAdd (ToIsabelle.frame c.body.lower).count u, e,
      by simpa only [view, Fin.append_left] using hu⟩

theorem fits_rhs : (c.view i).Fits (ToIsabelle.frame (c.lhs i)).count c.body.lower where
  locals j := List.Subset.trans ((ToIsabelle.fits c.body.lower).locals j) (List.subset_append_right ..)
  body := List.Subset.trans (ToIsabelle.fits c.body.lower).body (List.subset_append_right ..)
  globals j hj := by
    obtain ⟨u, e, hu⟩ := (ToIsabelle.fits c.body.lower).globals j hj
    exact ⟨Fin.natAdd (ToIsabelle.frame (c.lhs i)).count u, by simp [e],
      by simpa only [view, Fin.append_right] using hu⟩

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
