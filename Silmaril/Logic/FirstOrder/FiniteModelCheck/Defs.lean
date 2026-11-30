module

public import Mathlib.ModelTheory.Semantics
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Executable finite relational model checking

A signature lists the arities of its relation symbols. Equality is logical equality and the
language has no function symbols. A table has one Boolean entry per symbol and argument tuple.
-/

namespace Silmaril.Logic.FirstOrder.FiniteModelCheck

open FirstOrder.Language

/-- A finite family of relation symbols with specified arities. -/
structure Signature where
  symbols : Nat
  arity : Fin symbols → Nat

/-- The Mathlib language presented by a signature. The symbol index distinguishes symbols of
the same arity. -/
abbrev Signature.language (σ : Signature) : FirstOrder.Language where
  Functions _ := Empty
  Relations k := {r : Fin σ.symbols // σ.arity r = k}

instance (σ : Signature) : σ.language.IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)

variable {σ : Signature} {n : Nat}

/-- A relation-table position consists of a symbol and a tuple of its arity. -/
abbrev Position (σ : Signature) (n : Nat) :=
  Σ r : Fin σ.symbols, Fin (σ.arity r) → Fin n

/-- A Boolean interpretation on the carrier `Fin n`. -/
abbrev Interpretation (σ : Signature) (n : Nat) := Position σ n → Bool

/-- Interpret a Mathlib relation symbol by looking up its bit at the given tuple. -/
def Interpretation.rel (table : Interpretation σ n) {k : Nat}
    (r : σ.language.Relations k) (args : Fin k → Fin n) : Bool :=
  table ⟨r.1, args ∘ Fin.cast r.2⟩

/-- View a Boolean table as a Mathlib first-order structure. -/
@[instance_reducible]
def Interpretation.toStructure (table : Interpretation σ n) : σ.language.Structure (Fin n) where
  funMap f _ := Empty.elim f
  RelMap r args := table.rel r args = true

/-- The number of table entries, including one entry per nullary symbol. -/
def positionCount (σ : Signature) (n : Nat) : Nat :=
  ∑ r : Fin σ.symbols, n ^ σ.arity r

/-- Index the relation blocks in symbol order, with tuples in increasing base-`n` code order
(the first coordinate is the least significant digit). -/
def positionEquiv (σ : Signature) (n : Nat) : Position σ n ≃ Fin (positionCount σ n) :=
  (Equiv.sigmaCongrRight fun _ => finFunctionFinEquiv).trans finSigmaFinEquiv

/-- Read the bits of a numerical code in the order given by `positionEquiv`. -/
def interpretationOfCode (σ : Signature) (n code : Nat) : Interpretation σ n :=
  fun pos => code.testBit (positionEquiv σ n pos).val

/-- Enumerate all Boolean tables on the given carrier. -/
def interpretations (σ : Signature) (n : Nat) : List (Interpretation σ n) :=
  (List.range (2 ^ positionCount σ n)).map (interpretationOfCode σ n)

/-- In a relational language, a term evaluates by looking up its variable. -/
def evalTerm {α : Type*} (v : α → Fin n) : σ.language.Term α → Fin n
  | .var a => v a
  | .func f _ => Empty.elim f

/-- Check a bounded formula with assignments to its free variables and in-scope bound variables. -/
def eval {α : Type*} (table : Interpretation σ n) (v : α → Fin n) :
    {k : Nat} → σ.language.BoundedFormula α k → (Fin k → Fin n) → Bool
  | _, .falsum, _ => false
  | _, .equal s t, xs => evalTerm (Sum.elim v xs) s == evalTerm (Sum.elim v xs) t
  | _, .rel r ts, xs => table.rel r (fun i => evalTerm (Sum.elim v xs) (ts i))
  | _, .imp p q, xs => !eval table v p xs || eval table v q xs
  | _, .all p, xs => (List.finRange n).all (fun x => eval table v p (Fin.snoc xs x))

/-- Check a sentence in the supplied table. -/
def evalSentence (table : Interpretation σ n) (φ : σ.language.Sentence) : Bool :=
  eval table default φ default

/-- Decide whether the sentence has a model of the given positive size by exhaustive search. -/
def spectrumDecide (φ : σ.language.Sentence) (n : Nat) : Bool :=
  (0 < n) && (interpretations σ n).any (fun table => evalSentence table φ)

end Silmaril.Logic.FirstOrder.FiniteModelCheck
