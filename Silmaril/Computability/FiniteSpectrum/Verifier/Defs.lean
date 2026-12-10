module

public import Silmaril.Computability.FiniteSpectrum.CertificateBounds.Defs

/-!
# Counted verification of binary finite-model spectra

The signature and closed sentence are fixed program data. The two inputs are read-only bit
strings with an end marker. See the verifier contract in `docs/projects/computability/finite-spectrum-verifier.md`
for the word operations and the correspondence between cursor scans and the list recursions.
-/

@[expose] public section

namespace Silmaril.Computability.FiniteSpectrum.Verifier

open CertificateBounds Logic.FirstOrder.FiniteModelCheck FirstOrder.Language

/-- Result and instrumentation for an execution. `steps` charges word instructions, and
`peak` records an upper bound on the unsigned register values in the arithmetic and loops. -/
structure Run (α : Type) where
  value : α
  steps : Nat
  peak : Nat

/-- Add a local instruction charge and include the largest value used by those instructions. -/
def Run.charge {α : Type} (run : Run α) (steps peak : Nat) : Run α :=
  ⟨run.value, steps + run.steps, max peak run.peak⟩

/-- Run two consecutive fragments, passing the first result to the second. -/
def Run.bind {α β : Type} (run : Run α) (next : α → Run β) : Run β :=
  let result := next run.value
  ⟨result.value, run.steps + result.steps, max run.peak result.peak⟩

/-- Horner scan after the initial one bit. -/
def parseTail : List Bool → Nat → Run Nat
  | [], acc => ⟨acc, 8, acc⟩
  | bit :: rest, acc => (parseTail rest (2 * acc + bit.toNat)).charge 8 (max 2 acc)

/-- Read a positive canonical binary size. Empty input and an initial zero are rejected. -/
def parseSize : List Bool → Run (Option Nat)
  | true :: rest => (parseTail rest 1).bind fun n => ⟨some n, 8, 1⟩
  | _ => ⟨none, 8, 1⟩

/-- Inspect the expected table prefix and its end marker. An overlong certificate is
rejected as soon as there is a bit where the end marker belongs. -/
def exactLength : Nat → List Bool → Run Bool
  | 0, bits => ⟨bits.isEmpty, 8, 0⟩
  | n + 1, [] => ⟨false, 8, n + 1⟩
  | n + 1, _ :: rest => (exactLength n rest).charge 8 (n + 1)

/-- Read a bit by scanning from the first certificate cell. Missing bits return false. -/
def scanBit : Nat → List Bool → Run Bool
  | i, [] => ⟨false, 8, i⟩
  | 0, bit :: _ => ⟨bit, 8, 0⟩
  | i + 1, _ :: rest => (scanBit i rest).charge 8 (i + 1)

/-- One multiplication per successor arity. The arity is fixed program data. -/
def blockSize (n : Nat) : Nat → Run Nat
  | 0 => ⟨1, 8, 1⟩
  | a + 1 => (blockSize n a).bind fun p => ⟨p * n, 8, max n (p * n)⟩

/-- Consecutive blocks in the certificate, each of the given fixed arity. -/
def blockSum (n : Nat) : List Nat → Run Nat
  | [] => ⟨0, 8, 0⟩
  | a :: arities =>
    (blockSize n a).bind fun p =>
      (blockSum n arities).bind fun s => ⟨p + s, 8, p + s⟩

/-- The fixed arities in symbol order. -/
def arities (σ : Signature) : List Nat := List.ofFn σ.arity

/-- The fixed arities before symbol `r` in the certificate. -/
def precedingArities {σ : Signature} (r : Fin σ.symbols) : List Nat :=
  List.ofFn fun i : Fin r.val => σ.arity (Fin.castLE r.isLt.le i)

/-- Mixed-radix index with the first variable as the least significant digit. -/
def tupleOffset (n : Nat) : {a : Nat} → (Fin a → Fin n) → Run Nat
  | 0, _ => ⟨0, 8, 0⟩
  | _a + 1, args =>
    (tupleOffset n (args ∘ Fin.succ)).bind fun rest =>
      let i := (args 0).val + n * rest
      ⟨i, 8, max n i⟩

/-- In a closed relational formula, every term is an in-scope variable slot. -/
def termSlot {σ : Signature} {k : Nat} : σ.language.Term (Empty ⊕ Fin k) → Fin k
  | .var (.inr i) => i
  | .var (.inl e) | .func e _ => Empty.elim e

/-- Visit every value below the counter, in descending order. Each iteration
charges the counter test, decrement, assignment, and Boolean combination. -/
def allValues {n : Nat} (visit : Fin n → Run Bool) :
    (count : Nat) → count ≤ n → Bool → Run Bool
  | 0, _, acc => ⟨acc, 8, 0⟩
  | count + 1, h, acc =>
    (visit ⟨count, h⟩).bind fun bit =>
      (allValues visit count (Nat.le_of_succ_le h) (acc && bit)).charge 8 (count + 1)

/-- Evaluate the fixed syntax tree. Equality reads two assignment slots.
A relation visit computes its block and tuple offsets before scanning the certificate. -/
def eval {σ : Signature} (n : Nat) (bits : List Bool) :
    {k : Nat} → σ.language.BoundedFormula Empty k → (Fin k → Fin n) → Run Bool
  | _, .falsum, _ => ⟨false, 8, 0⟩
  | _, .equal s t, xs =>
    let a := (xs (termSlot s)).val
    let b := (xs (termSlot t)).val
    ⟨a == b, 8, max a b⟩
  | _, .rel r ts, xs =>
    (blockSum n (precedingArities (σ := σ) r.1)).bind fun block =>
      (tupleOffset n (fun i => xs (termSlot (ts (Fin.cast r.2 i))))).bind fun tuple =>
        (scanBit (block + tuple) bits).charge 8 (block + tuple)
  | _, .imp p q, xs =>
    (eval n bits p xs).bind fun a =>
      (eval n bits q xs).bind fun b => ⟨!a || b, 8, 0⟩
  | _, .all p, xs =>
    (allValues (fun x => eval n bits p (Fin.snoc xs x)) n (Nat.le_refl n) true).charge 8 n

/-- Parse, check the certificate's length with a bounded scan, and evaluate the sentence. -/
def verify {σ : Signature} (φ : σ.language.Sentence)
    (input certificate : List Bool) : Run Bool :=
  (parseSize input).bind fun result =>
    match result with
    | none => ⟨false, 8, 0⟩
    | some n =>
      (blockSum n (arities σ)).bind fun size =>
        (exactLength size certificate).bind fun valid =>
          if valid then (eval n certificate φ Fin.elim0).charge 8 0
          else ⟨false, 8, 0⟩

/-- A signature-dependent charge covering all offset arithmetic in a visit. -/
def layoutWork (σ : Signature) : Nat :=
  24 + σ.symbols * (8 * (maxArity σ + 1) + 8) + 8 * (maxArity σ + 1)

/-- Unsigned word width for the verifier. The extra bits account for the symbol count,
the constant-size control values, and the boundary markers of the read-only inputs. -/
def wordWidth (σ : Signature) (m : Nat) : Nat :=
  2 + σ.symbols + (maxArity σ + 1) * m

end Silmaril.Computability.FiniteSpectrum.Verifier
