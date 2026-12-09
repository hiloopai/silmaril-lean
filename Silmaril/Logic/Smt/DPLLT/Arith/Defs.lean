module

public import Silmaril.Logic.Smt.DPLLT.Defs
public import Silmaril.Logic.LinArith.Integer.Defs

/-! # Checked linear integer theory lemmas over a typed atom table

A theory lemma is a clause over the indices of an `AtomMap`. Every index denotes its typed
UFLIA formula, so one atom has one interpretation at each of its uses. The checker reads the
negation of the clause as a conjunction of signed comparisons and translates it into the
sparse rows of `LinArith`. A `LinArith.Integer` certificate refuting those rows proves the
clause in every UFLIA model.

**Supported literals.** An atom must be `s ≤ t`, `s < t` or `s = t` at sort `Int`. Under the
integer semantics a negated `s ≤ t` is `t - s ≤ -1` and `s < t` is `s - t ≤ -1`. An asserted
equality contributes two rows. A negated equality is a disjunction and is not supported.
Boolean atoms, Boolean UF applications and comparisons at other sorts are rejected; they are
never given an arithmetic reading.

**Integer terms.** Literals, `+`, `-` and scaling by a literal are interpreted. Every other
integer term, such as a UF application or an integer `ite`, is a leaf. A `LeafKey` names leaves
by arithmetic variables; an unnamed leaf makes the clause unsupported. Distinct names may denote
equal terms, which only weakens the rows. Equal names must denote equal terms (`injective`),
so a variable has one value per model.

Rejection gives no semantic conclusion. No certificate is searched for.
-/

@[expose] public section

namespace Silmaril.Logic.Smt.DPLLT.Arith

open Silmaril.Logic.LinArith (Ineq System)

variable {U : Type} {A : Uflia.Signature U}

/-- Arithmetic variable names for integer leaves. Equal names denote equal terms. -/
structure LeafKey (A : Uflia.Signature U) where
  key : Uflia.Term A .int → Option Nat
  injective : ∀ {p q : Uflia.Term A .int} {j : Nat}, key p = some j → key q = some j → p = q

/-- The linear form `∑ (j, a) ∈ coeffs, a * x j + constant`. -/
structure Linear where
  coeffs : List (Nat × Int)
  constant : Int

namespace Linear

def add (a b : Linear) : Linear := ⟨a.coeffs ++ b.coeffs, a.constant + b.constant⟩

def scale (c : Int) (a : Linear) : Linear :=
  ⟨a.coeffs.map fun e => (e.1, c * e.2), c * a.constant⟩

def sub (a b : Linear) : Linear := a.add (b.scale (-1))

/-- The row `a ≤ bound`, moving the constant to the right-hand side. -/
def atMost (a : Linear) (bound : Int) : Ineq := ⟨a.coeffs, bound - a.constant⟩

end Linear

/-- A named leaf is one variable with coefficient one. -/
def leaf (k : LeafKey A) (t : Uflia.Term A .int) : Option Linear :=
  (k.key t).map fun j => ⟨[(j, 1)], 0⟩

/-- Interpret linear integer structure; other integer terms are leaves. -/
def linear (k : LeafKey A) {sort : Uflia.SortCode U} (t : Uflia.Term A sort) :
    sort = .int → Option Linear :=
  match t with
  | .var i => i.elim0
  | .app op args =>
    match (show Uflia.Operation A _ _ _ from op) with
    | .integer c => fun _ => some ⟨[], c⟩
    | .add => fun _ => do
      let a ← linear k (args 0) rfl
      let b ← linear k (args 1) rfl
      pure (a.add b)
    | .sub => fun _ => do
      let a ← linear k (args 0) rfl
      let b ← linear k (args 1) rfl
      pure (a.sub b)
    | .scale c => fun _ => (linear k (args 0) rfl).map (Linear.scale c)
    | .uf symbol => fun h => leaf k (cast (congrArg (Uflia.Term A) h) (.app (.uf symbol) args))
    | .ite s => fun h => leaf k (cast (congrArg (Uflia.Term A) h) (.app (.ite s) args))
    | .boolean _ | .le | .lt | .eq _ | .not | .and | .or => fun h => nomatch h
termination_by structural t

/-- The row `s - t ≤ bound`. -/
def difference (k : LeafKey A) (s t : Uflia.Term A .int) (bound : Int) : Option Ineq := do
  let a ← linear k s rfl
  let b ← linear k t rfl
  pure ((a.sub b).atMost bound)

/-- The integer rows of a comparison atom asserted with the given polarity. -/
def literalRows (k : LeafKey A) {sort : Uflia.SortCode U} (φ : Uflia.Term A sort)
    (positive : Bool) : sort = .bool → Option System :=
  match φ with
  | .var i => i.elim0
  | .app op args =>
    match (show Uflia.Operation A _ _ _ from op), positive with
    | .le, true => fun _ => (difference k (args 0) (args 1) 0).map ([·])
    | .le, false => fun _ => (difference k (args 1) (args 0) (-1)).map ([·])
    | .lt, true => fun _ => (difference k (args 0) (args 1) (-1)).map ([·])
    | .lt, false => fun _ => (difference k (args 1) (args 0) 0).map ([·])
    | .eq .int, true => fun _ => do
      let r ← difference k (args 0) (args 1) 0
      let r' ← difference k (args 1) (args 0) 0
      pure [r, r']
    | _, _ => fun _ => none

/-- The rows of a conjunction of signed atoms of the table. -/
def trailRows (k : LeafKey A) (atoms : AtomMap A) : Trail atoms → Option System
  | [] => some []
  | l :: σ => do
    let r ← literalRows k atoms.formulas[l.atom] l.positive rfl
    let rs ← trailRows k atoms σ
    pure (r ++ rs)

/-- The negation of a clause, as a conjunction of signed atoms. -/
def negation {atoms : AtomMap A} (C : Clause atoms) : Trail atoms :=
  C.map fun l => ⟨l.atom, !l.positive⟩

/-- Integer infeasibility evidence: a Farkas certificate for the rational relaxation, or one
exhaustive integer split with a Farkas certificate for each branch. -/
inductive Certificate where
  | farkas (weights : List Int)
  | split (certificate : LinArith.Integer.SplitCertificate)

/-- Run the existing `LinArith` checker for the chosen form of evidence. -/
def Certificate.check (rows : System) : Certificate → Bool
  | .farkas weights => LinArith.checkCert rows weights
  | .split certificate => LinArith.Integer.checkSplit rows certificate

/-- Accept a clause when its negation has rows and the certificate refutes them. -/
def checkClause (k : LeafKey A) (atoms : AtomMap A) (C : Clause atoms)
    (certificate : Certificate) : Bool :=
  match trailRows k atoms (negation C) with
  | some rows => certificate.check rows
  | none => false

end Silmaril.Logic.Smt.DPLLT.Arith
