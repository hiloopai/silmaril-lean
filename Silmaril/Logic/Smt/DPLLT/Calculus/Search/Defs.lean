module

public import Silmaril.Logic.Smt.DPLLT.Calculus.Thms
import Silmaril.Proofs.Logic.Smt.DPLLT.Calculus.Search.Local

/-! # Reference search for checked ground DPLL(T) -/

@[expose] public section

namespace Silmaril.Logic.Smt.DPLLT.Calculus.Search

variable {U : Type} {A : Uflia.Signature U} {atoms : AtomMap A}

/-- Unassigned indices in the order used for splitting. -/
def freshAtoms (σ : Trail atoms) : List atoms.Index :=
  (List.finRange atoms.formulas.size).filter fun i => decide (Fresh σ i)

private theorem mem_freshAtoms {σ : Trail atoms} {i : atoms.Index} :
    i ∈ freshAtoms σ ↔ Fresh σ i := by
  simp [freshAtoms]

/-- The next Boolean step, with the local premises of the selected calculus rule. -/
inductive Step (F : Problem atoms) (σ : Trail atoms) where
  | conflict (C : Clause atoms) (member : C ∈ F) (falsifies : Falsifies σ C)
  | unit (C : Clause atoms) (l : Literal atoms) (member : C ∈ F) (unit : IsUnit σ C l)
  | split (l : Literal atoms) (fresh : Fresh σ l.atom)
  | leaf (total : Total σ) (clear : ∀ C ∈ F, ¬ Falsifies σ C)

/-- Check clauses in input order, then unit literals in input order. If neither
applies, split positively on the least unassigned index or query a total trail. -/
def step (F : Problem atoms) (σ : Trail atoms) : Step F σ :=
  match h : F.find? (fun C => decide (Falsifies σ C)) with
  | some C => .conflict C (List.mem_of_find?_eq_some h) (by
      have hit := List.find?_some h
      exact of_decide_eq_true hit)
  | none =>
    let unit := F.attach.findSome? fun C => C.val.findSome? fun l =>
      if h : IsUnit σ C.val l then some (Step.unit C.val l C.property h) else none
    match unit with
    | some s => s
    | none =>
      match hAtoms : freshAtoms σ with
      | i :: _ => .split ⟨i, true⟩ (by exact mem_freshAtoms.mp (by simp [hAtoms]))
      | [] => .leaf (fun i hi => by simpa [hAtoms] using mem_freshAtoms.mpr hi)
          (fun C hC hf => List.find?_eq_none.mp h C hC (decide_eq_true hf))

variable {F : Problem atoms} {σ : Trail atoms}

def Step.isLeaf : Step F σ → Bool
  | .leaf .. => true
  | _ => false

def Step.children : Step F σ → List (Trail atoms)
  | .unit _ l _ _ => [l :: σ]
  | .split l _ => [l :: σ, opposite l :: σ]
  | _ => []

/-- An oracle query in the Boolean search tree with both split branches included. -/
inductive LiveLeaf (F : Problem atoms) : Trail atoms → Trail atoms → Prop where
  | here {start : Trail atoms} (live : (step F start).isLeaf = true) : LiveLeaf F start start
  | descend {start child leaf : Trail atoms} (next : child ∈ (step F start).children)
      (live : LiveLeaf F child leaf) : LiveLeaf F start leaf

/-- Search from a given trail. Every recursive call assigns one fresh atom.
Unknown on the first branch still permits a SAT witness on the second branch. -/
def searchFrom (oracle : TheoryOracle atoms) (F : Problem atoms) (σ : Trail atoms) :
    Option (CheckedResult oracle F σ) :=
  match step F σ with
  | .conflict _ member falsifies => some ⟨.unsat, .clauseConflict member falsifies⟩
  | .unit _ l member unit =>
    (searchFrom oracle F (l :: σ)).map fun ⟨result, d⟩ => ⟨result, .unit member unit d⟩
  | .split l fresh =>
    match searchFrom oracle F (l :: σ) with
    | some ⟨.sat M, d⟩ => some ⟨.sat M, .decideSat fresh d⟩
    | some ⟨.unsat, d⟩ =>
      (searchFrom oracle F (opposite l :: σ)).map fun ⟨result, d'⟩ =>
        ⟨result, .backtrack fresh d d'⟩
    | none =>
      match searchFrom oracle F (opposite l :: σ) with
      | some ⟨.sat M, d⟩ => some ⟨.sat M, .decideSat (l := opposite l) fresh d⟩
      | _ => none
  | .leaf total clear =>
    match h : oracle σ with
    | none => none
    | some (.unsat refutes) => some ⟨.unsat, .theoryConflict (fun _ hm => hm) ⟨refutes, h⟩⟩
    | some (.sat M holds) => some ⟨.sat M, by exact Proofs.modelLeaf total clear holds⟩
termination_by (freshAtoms σ).length
decreasing_by all_goals
  apply Proofs.fresh_count_lt _ (List.mem_finRange _)
  first | exact unit.1 | exact fresh

/-- Reference solver for a typed ground CNF. `none` reports unknown. -/
def solve (oracle : TheoryOracle atoms) (F : Problem atoms) :
    Option (CheckedResult oracle F ([] : Trail atoms)) :=
  searchFrom oracle F []

variable {oracle : TheoryOracle atoms}

/-- The option contains a checked refutation. -/
def IsUnsat (answer : Option (CheckedResult oracle F σ)) : Prop :=
  answer.map Subtype.val = some .unsat

/-- The original ground CNF as a theory in the existing UFLIA institution. -/
def problemTheory (F : Problem atoms) : Set (Uflia.room A).Sen :=
  {φ | φ ∈ recompose atoms F}

/-- Forget the derivation after using its soundness to build a shared certificate. -/
def toCertificate (answer : CheckedResult oracle F []) :
    (Uflia.room A).Certificate (problemTheory F) :=
  match answer with
  | ⟨.unsat, d⟩ => .unsat d.unsat
  | ⟨.sat M, d⟩ => .sat M d.sat_model

end Silmaril.Logic.Smt.DPLLT.Calculus.Search
