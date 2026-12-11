module

public import Silmaril.Logic.Lem.Indreln.Positive.Defs

/-! # Nonrecursive definitions for open simultaneous clauses -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Positive.Compile

open Core Binders
open Indreln.Compile (Formula cond alls language intersection)

variable {n m : Nat} {F : Fragment} {σ : Signature n m}

/-- Both operands are already in the context of the candidate followed
by the fixed inputs and rule locals. Only the head predicate is weakened. -/
def clause {I : Telescope n} (r : Clause F σ I) : Formula F (under (predicateTypes σ) I.types) :=
  let p := (outer (predicateTypes σ) I.types).comp (outer _ r.locals.types)
  let head := Indreln.Compile.atom p (fun j => ⟨j, rfl⟩) r.head
  alls r.locals.types (cond (r.premise.map Hom.left) head (.bool true))

def clauses {I : Telescope n} : List (Clause F σ I) → Formula F (under (predicateTypes σ) I.types)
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
