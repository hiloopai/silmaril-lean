module

public import Silmaril.Logic.Smt.Euf.Defs
public import Mathlib.Data.Finset.Prod

/-! Finite saturation over the sorted subterms of a ground EUF problem. -/

@[expose] public section

namespace Silmaril.Logic.Smt.Euf.Finite

open Silmaril.Logic.Egg

variable {U : Type} {A : Uflia.Signature U}

/-- A ground term tagged with its sort. -/
abbrev Node (A : Uflia.Signature U) := (s : Uflia.SortCode U) × Term A s

/-- Enumerate the root and the subterms of every argument in profile order. -/
def subterms : {s : Uflia.SortCode U} → Term A s → List (Node A)
  | _, .var i => i.elim0
  | s, t@(.app (n := n) _ args) =>
    ⟨s, t⟩ :: (List.finRange n).flatMap fun i => subterms (args i)
termination_by structural _ t => t

def support (p : Problem A) : List (Node A) :=
  (p.equalities ++ p.disequalities).flatMap fun e => subterms e.lhs ++ subterms e.rhs

def endpoints (e : Atom A) : Node A × Node A :=
  (⟨e.sort, e.lhs⟩, ⟨e.sort, e.rhs⟩)

/-- Replay permits partial matchers. Saturation requires successful self-comparisons. -/
def MatchesSelf (ops : OpMatch A) : Prop :=
  ∀ {n w s} (op : A.operations n w s), (ops op op).isSome

/-- Match complete ordered application profiles and compare corresponding arguments.
Successful symbol self carry equality evidence from the Egg matcher. -/
def congruent [DecidableEq U] (ops : OpMatch A) (related : Node A → Node A → Bool) :
    Node A → Node A → Bool
  | ⟨s, .app (n := n) (w := w) op args⟩, ⟨t, .app (n := k) (w := v) op' args'⟩ => by
    by_cases hn : n = k
    · subst k
      by_cases hw : w = v
      · subst v
        by_cases hs : s = t
        · subst t
          exact (ops op op').isSome && (List.finRange n).all
            (fun i => related ⟨w i, args i⟩ ⟨w i, args' i⟩)
        · exact false
      · exact false
    · exact false
  | ⟨_, .var i⟩, _ => i.elim0
  | _, ⟨_, .var i⟩ => i.elim0

abbrev Table (A : Uflia.Signature U) := Finset (Node A × Node A)

section
variable [DecidableEq U] [DecidableEq (Node A)]

def Enabled (ops : OpMatch A) (nodes : Finset (Node A)) (premises r : Table A)
    (a b : Node A) : Prop :=
  a = b ∨ (a, b) ∈ premises ∨ (b, a) ∈ r ∨
  (∃ c ∈ nodes, (a, c) ∈ r ∧ (c, b) ∈ r) ∨
  congruent ops (fun x y => decide ((x, y) ∈ r)) a b = true

instance (ops : OpMatch A) (nodes : Finset (Node A)) (premises r : Table A) (a b : Node A) :
    Decidable (Enabled ops nodes premises r a b) := by
  unfold Enabled
  infer_instance

/-- Add all instances whose premises hold in the current table. Each new
entry lies in the square of the finite subterm set. -/
def round (ops : OpMatch A) (nodes : Finset (Node A)) (premises r : Table A) : Table A :=
  r ∪ (nodes ×ˢ nodes).filter fun (a, b) => Enabled ops nodes premises r a b

/-- Iterate the inflationary round with an early exit at a fixed point. -/
def saturateFrom (ops : OpMatch A) (nodes : Finset (Node A)) (premises : Table A) :
    Nat → Table A → Table A
  | 0, r => r
  | fuel + 1, r =>
    let next := round ops nodes premises r
    if next ⊆ r then r else saturateFrom ops nodes premises fuel next

/-- The pair universe bounds the number of strict rounds. -/
def table (ops : OpMatch A) (p : Problem A) : Table A :=
  let nodes := (support p).toFinset
  saturateFrom ops nodes (p.equalities.map endpoints).toFinset (nodes ×ˢ nodes).card ∅

end

/-- A conflict carries an Egg derivation for the selected input disequality.
The other branch carries existence of an SMT model for the conjunction. -/
inductive Result (p : Problem A) where
  | conflict (index : Fin p.disequalities.length)
      (derived : Closure p.equalities p.disequalities[index].lhs p.disequalities[index].rhs)
  | sat (existsModel : p.toSmt.Sat)

end Silmaril.Logic.Smt.Euf.Finite
