module

public import Mathlib.Data.Nat.Digits.Defs
public import Silmaril.Logic.FiniteSpectrum.Defs
public import Silmaril.Logic.FirstOrder.FiniteModelCheck.Defs

/-!
# Certificate bounds for binary finite-model spectra

The model certificate on `Fin n` has one Boolean for each relation and argument tuple.
The verifier uses the finite model checker’s existing position order and consumes an
exact-length bit string.

The operation budget uses an abstract model. An input digit and its arithmetic update
cost one unit. A visit allows a constant control charge and a scan of the whole table.
Variable access, assignment, equality, and calculation of the lookup position for the
fixed vocabulary are abstract operations. For a relational sentence every term is a
variable. The budget counts visits to both operands of an implication and all instances
of a quantifier, so it also bounds the visit schedule with short circuiting.
-/

@[expose] public section

namespace Silmaril.Computability.FiniteSpectrum.CertificateBounds

/-- Most significant bit first. Mathlib's digits of zero are empty. -/
def encodeSize (n : Nat) : List Bool :=
  ((Nat.digits 2 n).map fun d => d != 0).reverse

/-- Decode only canonical positive binary words. -/
def decodeSize : List Bool → Option Nat
  | true :: bits => some (Nat.ofDigits 2 ((true :: bits).reverse.map Bool.toNat))
  | _ => none

open Logic.FirstOrder.FiniteModelCheck

/-- The semantic spectrum restricted to canonical positive binary inputs. -/
def binarySpectrum {σ : Signature} (φ : σ.language.Sentence) : Set (List Bool) :=
  {x | ∃ n, decodeSize x = some n ∧ n ∈ Logic.FiniteSpectrum.spectrum φ}

/-- Largest relation arity, with zero for the empty signature. -/
def maxArity (σ : Signature) : Nat :=
  Finset.univ.sup σ.arity

/-- Read the model table from the certificate in the evaluator's position order. -/
def tableOfBits (σ : Signature) (n : Nat) (bits : List Bool)
    (h : bits.length = positionCount σ n) : Interpretation σ n :=
  fun pos => bits[(positionEquiv σ n pos).val]'(h.symm ▸ (positionEquiv σ n pos).isLt)

/-- Check an exact-length table by calling the existing per-model Boolean evaluator. -/
def checkCertificate {σ : Signature} (φ : σ.language.Sentence) (n : Nat)
    (bits : List Bool) : Bool :=
  if h : bits.length = positionCount σ n then evalSentence (tableOfBits σ n bits h) φ
  else false

open FirstOrder.Language in
/-- Number of formula nodes in the fixed syntax tree, ignoring terms. -/
def formulaNodes {L : FirstOrder.Language} {α : Type*} :
    {k : Nat} → L.BoundedFormula α k → Nat
  | _, .imp p q => 1 + formulaNodes p + formulaNodes q
  | _, .all p => 1 + formulaNodes p
  | _, .falsum | _, .equal .. | _, .rel .. => 1

open FirstOrder.Language in
/-- Maximum number of quantifiers on a root-to-leaf path. -/
def quantifierDepth {L : FirstOrder.Language} {α : Type*} :
    {k : Nat} → L.BoundedFormula α k → Nat
  | _, .imp p q => max (quantifierDepth p) (quantifierDepth q)
  | _, .all p => quantifierDepth p + 1
  | _, .falsum | _, .equal .. | _, .rel .. => 0

open FirstOrder.Language in
/-- Visits in exhaustive traversal on an `n`-element carrier. -/
def formulaVisits {L : FirstOrder.Language} {α : Type*} (n : Nat) :
    {k : Nat} → L.BoundedFormula α k → Nat
  | _, .imp p q => 1 + formulaVisits n p + formulaVisits n q
  | _, .all p => 1 + n * formulaVisits n p
  | _, .falsum | _, .equal .. | _, .rel .. => 1

/-- Budget for an input scan, an exact-length table scan, and the formula traversal on a
well-formed table. Each visit is charged two control units and two full table scans.
This budget uses abstract operations. A machine implementation needs its own step proof. -/
def operationBudget {σ : Signature} (φ : σ.language.Sentence)
    (n inputLength : Nat) : Nat :=
  inputLength + 1 + (positionCount σ n + 1) * (2 * formulaVisits n φ + 1)

end Silmaril.Computability.FiniteSpectrum.CertificateBounds
