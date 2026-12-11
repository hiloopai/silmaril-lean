module

public import Silmaril.Logic.Lem.Indreln.Positive.Defs

/-! # Nonrecursive definitions for open simultaneous clauses -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Positive.Compile

open Core Binders
open Indreln.Compile (Formula cond alls language intersection)

variable {n m : Nat} {F : Fragment} {σ : Signature n m}

/-- Both operands are already in the context of the candidate followed
by the rule locals. Only the predicate applied to the head is weakened. -/
def clause (r : Clause F σ) : Formula F (predicateTypes σ) :=
  let p := outer (predicateTypes σ) r.locals.types
  let head := Indreln.Compile.atom p (fun j => ⟨j, rfl⟩) r.head
  alls r.locals.types (cond (r.premise.map Hom.left) head (.bool true))

def clauses : List (Clause F σ) → Formula F (predicateTypes σ)
  | [] => .bool true
  | r :: rs => cond (clause r) (clauses rs) (.bool false)

/-- Intersection of the closed families. The input signature contains
no symbol for the candidate relations. -/
def declaration (rs : List (Clause F σ)) (i : Fin m) :
    Term (language F) (Fin.elim0 : Ctx n 0) (predicateTypes σ i) :=
  intersection (fun p => rename p (clauses rs)) i

def definitions (rs : List (Clause F σ)) : Definitions (language F) (declarations σ)
  | _, .rel i => declaration rs i

end Silmaril.Logic.Lem.Indreln.Positive.Compile
