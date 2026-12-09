module

public import Silmaril.Logic.Smt.DPLLT.Clausification.Defs
public import Silmaril.Logic.Smt.Uflia.Same.Thms

/-! # Direct clausification of ground UFLIA assertions, evaluable by the kernel

`encode test Γ` clausifies a nonclausal typed problem into an `AtomMap` of theory atoms and a
DIMACS CNF, without an AIG. It is a plain Tseitin encoder over lists, structurally recursive
in the source term, so the kernel can evaluate the table and the CNF (`decide +kernel`, `rfl`).
`Clausification.skeleton` builds the same kind of skeleton in Std's hash-consed AIG, whose
`mixHash` the kernel cannot reduce; that path is unchanged and stays the efficient one for
compiled code.

**Atoms and gates.** The source reading matches `skeleton`: comparisons, non-Boolean
equalities and Boolean UF applications are opaque theory atoms, appended to the table in order
of first occurrence. An optional `AtomTest` shares an atom with an earlier entry that it
proves equal; `AtomTest.structural` compares terms node by node. Every occurrence of `and`,
`or`, Boolean `=`, Boolean `ite` and a Boolean literal gets a fresh gate, defined by its Tseitin
clauses in both directions. Negation flips a literal and adds nothing. Gates are not shared.

**Numbering.** Theory atom `i` is DIMACS variable `i + 1`, the `AtomMap` convention, so
lemmas over the table abstract with `DPLLT.abstract`. Gate `j` is `atoms.size + j + 1`. Clauses
appear in source order: the definitions of a gate's subterms, then the gate's own definition,
and a unit clause after each assertion.

**Candidates.** An untrusted compiler may supply its own table and CNF. `Candidate.check`
recomputes the encoding and accepts only an identical CNF and a table that the atom test
matches entry by entry, so an accepted candidate has exactly the encoder's relation to `Γ`.

**Cost.** Each atom lookup scans the table, each gate appends to lists, and the kernel
evaluates all of it by unfolding: intended for small and medium examples, not as a
replacement for the compiled AIG path.
-/

@[expose] public section

namespace Silmaril.Logic.Smt.DPLLT.Clausification

variable {U : Type} {A : Uflia.Signature U}

/-- Structural equality as an atom test. -/
def AtomTest.structural [DecidableEq U] (sym : Uflia.SymbolTest A) : AtomTest A :=
  ⟨fun p q => Uflia.Term.same sym p q, Uflia.Term.eq_of_same⟩

/-- Every model of `Γ` extends to an assignment that realizes the atom table and satisfies
`cnf`. This is the one property of a clausification that refutation needs. -/
def Faithful (atoms : AtomMap A) (Γ : Uflia.Problem A) (cnf : SAT.CNF) : Prop :=
  ∀ M : Uflia.Model A, Γ.Holds M → ∃ τ, Realizes atoms M τ ∧ cnf.eval τ = true

namespace Direct

/-- A theory atom or a gate, by its position in its own table. -/
inductive Node where
  | atom (i : Nat)
  | gate (j : Nat)
  deriving DecidableEq, Repr

/-- A signed node. -/
abbrev Lit := Node × Bool

def Lit.neg (l : Lit) : Lit := (l.1, !l.2)

/-- The DIMACS variable of a node, given the final number of theory atoms. -/
def Node.var (atomCount : Nat) : Node → Nat
  | .atom i => i + 1
  | .gate j => atomCount + j + 1

def Lit.dimacs (atomCount : Nat) (l : Lit) : SAT.Lit :=
  if l.2 then Int.ofNat (l.1.var atomCount) else -Int.ofNat (l.1.var atomCount)

/-- The theory atoms, the gate formulas and the clauses emitted so far. -/
structure State (A : Uflia.Signature U) where
  atoms : List (Uflia.Formula A)
  gates : List (Uflia.Formula A)
  clauses : List (List Lit)

def State.empty : State A := ⟨[], [], []⟩

/-- The first table position that the test proves equal to `p`. -/
def lookup (t : AtomTest A) (p : Uflia.Formula A) : List (Uflia.Formula A) → Option Nat
  | [] => none
  | q :: qs => if t.compare p q then some 0 else (lookup t p qs).map (· + 1)

/-- A theory atom: reuse a matched entry or append a new one. -/
def atom (test : Option (AtomTest A)) (p : Uflia.Formula A) (st : State A) : State A × Lit :=
  match test.bind fun t => lookup t p st.atoms with
  | some i => (st, (.atom i, true))
  | none => ({ st with atoms := st.atoms ++ [p] }, (.atom st.atoms.length, true))

/-- Name `f` by a fresh gate and append the gate's definition. -/
def gate (f : Uflia.Formula A) (definition : Lit → List (List Lit)) (st : State A) :
    State A × Lit :=
  let g : Lit := (.gate st.gates.length, true)
  (⟨st.atoms, st.gates ++ [f], st.clauses ++ definition g⟩, g)

/-! Tseitin definitions of `g ↔ op …`. -/

def constDef (b : Bool) (g : Lit) : List (List Lit) := [[if b then g else g.neg]]

def andDef (a b g : Lit) : List (List Lit) := [[g.neg, a], [g.neg, b], [g, a.neg, b.neg]]

def orDef (a b g : Lit) : List (List Lit) := [[g.neg, a, b], [g, a.neg], [g, b.neg]]

def iffDef (a b g : Lit) : List (List Lit) :=
  [[g.neg, a.neg, b], [g.neg, a, b.neg], [g, a, b], [g, a.neg, b.neg]]

def iteDef (c a b g : Lit) : List (List Lit) :=
  [[g.neg, c.neg, a], [g.neg, c, b], [g, c.neg, a.neg], [g, c, b.neg]]

/-- Encode a Boolean term, returning the literal that names it. -/
def formula (test : Option (AtomTest A)) {sort : Uflia.SortCode U} (p : Uflia.Term A sort)
    (st : State A) : sort = .bool → State A × Lit :=
  match p with
  | .var i => i.elim0
  | .app op args =>
    match (show Uflia.Operation A _ _ _ from op) with
    | .boolean b => fun _ => gate (.app (.boolean b) args) (constDef b) st
    | .not => fun _ =>
      let r := formula test (args 0) st rfl
      (r.1, r.2.neg)
    | .and => fun _ =>
      let l := formula test (args 0) st rfl
      let r := formula test (args 1) l.1 rfl
      gate (.app .and args) (andDef l.2 r.2) r.1
    | .or => fun _ =>
      let l := formula test (args 0) st rfl
      let r := formula test (args 1) l.1 rfl
      gate (.app .or args) (orDef l.2 r.2) r.1
    | .eq .bool => fun _ =>
      let l := formula test (args 0) st rfl
      let r := formula test (args 1) l.1 rfl
      gate (.app (.eq .bool) args) (iffDef l.2 r.2) r.1
    | .ite .bool => fun _ =>
      let c := formula test (args 0) st rfl
      let l := formula test (args 1) c.1 rfl
      let r := formula test (args 2) l.1 rfl
      gate (.app (.ite .bool) args) (iteDef c.2 l.2 r.2) r.1
    | .uf symbol => fun h =>
      atom test (cast (congrArg (Uflia.Term A) h) (.app (.uf symbol) args)) st
    | .le => fun _ => atom test (.app .le args) st
    | .lt => fun _ => atom test (.app .lt args) st
    | .eq .int => fun _ => atom test (.app (.eq .int) args) st
    | .eq (.user s) => fun _ => atom test (.app (.eq (.user s)) args) st
    | .integer _ | .add | .sub | .scale _ | .ite .int | .ite (.user _) => fun h => nomatch h
termination_by structural p

/-- Encode each assertion and assert its literal by a unit clause. -/
def problem (test : Option (AtomTest A)) : Uflia.Problem A → State A → State A
  | [], st => st
  | p :: ps, st =>
    let r := formula test p st rfl
    problem test ps { r.1 with clauses := r.1.clauses ++ [[r.2]] }

/-- The theory atom table, the gate formulas and the DIMACS CNF of a problem. -/
structure Encoding (A : Uflia.Signature U) where
  atoms : AtomMap A
  gates : Array (Uflia.Formula A)
  cnf : SAT.CNF

def State.encoding (st : State A) : Encoding A :=
  ⟨⟨⟨st.atoms⟩⟩, ⟨st.gates⟩, st.clauses.map (·.map (Lit.dimacs st.atoms.length))⟩

/-- Clausify a problem from an empty table. -/
def encode (test : Option (AtomTest A)) (Γ : Uflia.Problem A) : Encoding A :=
  (problem test Γ .empty).encoding

/-- A table and CNF proposed by an untrusted compiler. -/
structure Candidate (A : Uflia.Signature U) where
  atoms : AtomMap A
  cnf : SAT.CNF

/-- Equal length and the test accepts each pair of entries. -/
def sameAtoms (t : AtomTest A) : List (Uflia.Formula A) → List (Uflia.Formula A) → Bool
  | [], [] => true
  | p :: ps, q :: qs => t.compare p q && sameAtoms t ps qs
  | _, _ => false

/-- Accept exactly the encoder's CNF and a table the test matches to the encoder's. -/
def Candidate.check (test : AtomTest A) (Γ : Uflia.Problem A) (c : Candidate A) : Bool :=
  let e := encode (some test) Γ
  c.cnf == e.cnf && sameAtoms test e.atoms.formulas.toList c.atoms.formulas.toList

end Direct

end Silmaril.Logic.Smt.DPLLT.Clausification
