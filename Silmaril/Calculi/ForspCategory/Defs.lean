module

public import Silmaril.Calculi.ForspTyped.Partial.Defs
import Silmaril.Proofs.Calculi.ForspCategory.Boundary

/-!
# Composable untyped Forsp programs

Only the top-level spine must end at an instruction boundary. Embedded
objects, including code created at run time, are unrestricted.
-/

@[expose] public section
namespace Silmaril.Calculi.ForspCategory

open Forsp ForspTyped

variable {S D P W : Type} {q : S}

abbrev Balanced (q : S) (xs : List (Obj S D P)) := Partial.Boundary q xs

theorem Balanced.append {xs ys : List (Obj S D P)} (hx : Balanced q xs) (hy : Balanced q ys) :
    Balanced q (xs ++ ys) :=
  Proofs.boundary_append hx hy

/-- A raw instruction stream with no pending top-level quote. -/
abbrev Program (q : S) (D P : Type) := {xs : List (Obj S D P) // Balanced q xs}

namespace Program

def skip : Program q D P := ⟨[], .nil⟩

def quote (v : Obj S D P) : Program q D P := ⟨[.sym q, v], .quote .nil⟩

def word (v : Obj S D P) (h : v ≠ .sym q) : Program q D P := ⟨[v], .word h .nil⟩

/-- Execute the prefix first, in the same scope as the suffix. -/
def seq (f g : Program q D P) : Program q D P :=
  ⟨f.val ++ g.val, Balanced.append f.property g.property⟩

def body (f : Program q D P) : Obj S D P := .list f.val

def start (f : Program q D P) (st : ListStore S D P W) : ListConfig S D P W :=
  ⟨.code f.body, st, []⟩

end Program

/-- Least-fixed-point semantics with finite success and fault observations. -/
def denote [DecidableEq S] (rules : Rules S W) (spec : PrimSpec S D P W)
    (f : Program rules.quote D P) : Partial.Transformer S D P W :=
  Partial.denote rules spec f.body

/-- A calling convention may restrict initial stores and select or project
outcomes, using the input and initial store when checking a return. -/
structure View (S D P W I O : Type) where
  input : I → ListStore S D P W → Prop
  output : I → ListStore S D P W → Partial.Outcome S D P W → O → Prop

def View.observe {I O : Type} (v : View S D P W I O) (f : Partial.Transformer S D P W)
    (i : I) (o : O) : Prop :=
  ∃ st r, v.input i st ∧ f st r ∧ v.output i st r o

def View.full : View S D P W (ListStore S D P W) (Partial.Outcome S D P W) :=
  ⟨Eq, fun _ _ => Eq⟩

end Silmaril.Calculi.ForspCategory
