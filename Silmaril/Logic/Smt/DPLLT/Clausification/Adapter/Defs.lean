module

public import Silmaril.Logic.Smt.DPLLT.Clausification.Defs
public import Silmaril.Logic.Smt.DPLLT.Calculus.Search.Defs
import Mathlib.Data.List.Dedup

/-! # Boolean gate variables for the ground DPLL(T) search -/

@[expose] public section

namespace Silmaril.Logic.Smt.DPLLT.Clausification.Adapter

variable {U : Type} {A : Uflia.Signature U}

/-- The original symbols and a disjoint family of fresh nullary Boolean symbols. -/
inductive Symbol (A : Uflia.Signature U) :
    (n : Nat) → (Fin n → Uflia.SortCode U) → Uflia.SortCode U → Type where
  | original {n inputs output} : A.operations n inputs output → Symbol A n inputs output
  | gate (v : Nat) : Symbol A 0 Fin.elim0 .bool

def signature (A : Uflia.Signature U) : Uflia.Signature U := ⟨Symbol A⟩

def inclusion (A : Uflia.Signature U) : Quiver.Hom A (signature A) :=
  ⟨Symbol.original⟩

def gate (v : Nat) : Uflia.Formula (signature A) :=
  .app (.uf (Symbol.gate v)) (fun i => i.elim0)

/-- Interpret gates by their chosen Boolean values while preserving all original operations. -/
def expand (M : Uflia.Model A) (value : Nat → Bool) : Uflia.Model (signature A) :=
  ⟨M.carriers, fun symbol args =>
    match symbol with
    | .original op => M.operation op args
    | .gate v => value v⟩

variable (s : Skeleton A)

/-- Include every original variable and only the auxiliary variables used by the CNF.
Retain the order of first occurrences. -/
def variableTable : List Nat :=
  (List.range' 1 s.atoms.formulas.size ++
    s.cnf.flatMap (fun C => C.map SAT.Lit.var)).reverse.dedup.reverse

/-- Original DIMACS variables denote renamed source terms. Auxiliary variables denote gates. -/
def formula : Nat → Uflia.Formula (signature A)
  | 0 => gate 0
  | v + 1 =>
    if h : v < s.atoms.formulas.size then (s.atoms.formulas[v]).map (inclusion A)
    else gate (v + 1)

def atoms : AtomMap (signature A) :=
  ⟨(variableTable s).toArray.map (formula s)⟩

def variableAt (i : (atoms s).Index) : Nat :=
  (variableTable s)[i.val]'(by simpa [atoms] using i.isLt)

def indexOf (v : Nat) (h : v ∈ variableTable s) : (atoms s).Index :=
  ⟨(variableTable s).idxOf v, by simpa [atoms] using List.idxOf_lt_length_of_mem h⟩

theorem literal_mem_variableTable {C : SAT.Clause} (hC : C ∈ s.cnf) (l : SAT.Lit) (hl : l ∈ C) :
    l.var ∈ variableTable s := by
  apply List.mem_reverse.mpr
  apply List.mem_dedup.mpr
  exact List.mem_reverse.mpr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨C, hC, List.mem_map_of_mem hl⟩))

/-- Translate every emitted clause, retaining its literals, their signs and their order. -/
def problem : Problem (atoms s) :=
  s.cnf.attach.map fun C =>
    C.val.attach.map fun l => ⟨indexOf s l.val.var (literal_mem_variableTable s C.property l.val l.property), l.val.pos⟩

/-- Return a search literal to the frontend's signed variable space. -/
def dimacs (l : Literal (atoms s)) : SAT.Lit :=
  if l.positive then Int.ofNat (variableAt s l.atom) else -(Int.ofNat (variableAt s l.atom))

/-- The query passed to the caller's oracle, in the frontend's original atom table. -/
def projectQuery (trail : Trail (atoms s)) : Trail s.atoms :=
  s.projectTrail (trail.map (dimacs s))

/-- The chosen gate values are read from the search trail. Unassigned gates default to false. -/
def gateValues (trail : Trail (atoms s)) (v : Nat) : Bool :=
  trail.any fun l => variableAt s l.atom == v && l.positive

/-- The original assertions as a theory of the original UFLIA room. -/
def sourceTheory (Γ : Uflia.Problem A) : Set (Uflia.room A).Sen := {φ | φ ∈ Γ}

abbrev SourceCertificate (Γ : Uflia.Problem A) :=
  (Uflia.room A).Certificate (sourceTheory Γ)

/-- An oracle for precisely the original atom table produced by this frontend invocation. -/
abbrev Oracle (Γ : Uflia.Problem A) (test : Option (AtomTest A) := none) :=
  Calculus.TheoryOracle (skeleton Γ test).atoms

/-- The refutation problem for proving a ground goal from ground premises. -/
def negatedGoal (Γ : Uflia.Problem A) (goal : Uflia.Formula A) : Uflia.Problem A :=
  .app .not (fun _ => goal) :: Γ

end Silmaril.Logic.Smt.DPLLT.Clausification.Adapter
