module

public import Silmaril.Computability.FiniteSpectrum.Verifier.Defs

/-!
# Nondeterministic word program for finite-model spectra

The fixed program first runs the counted binary scan and layout arithmetic. On success it
fills a writable bit bank, from right to left, with one binary choice per cell. It then calls
the counted verifier with the bank as its read-only certificate input. The model and its
instruction charges are specified in `docs/projects/computability/finite-spectrum-nondeterministic.md`.
-/

@[expose] public section

namespace Silmaril.Computability.FiniteSpectrum.Nondeterministic

open CertificateBounds Logic.FirstOrder.FiniteModelCheck
open Verifier (Run parseSize blockSum arities)

/-- Scan the size and compute the exact table length with the verifier's word routines. -/
def prepare (σ : Signature) (input : List Bool) : Run (Option Nat) :=
  (parseSize input).bind fun result =>
    match result with
    | none => ⟨none, 0, 0⟩
    | some n => (blockSum n (arities σ)).bind fun length => ⟨some length, 0, 0⟩

/-- At cursor `remaining`, `suffix` describes the cells already filled to its right.
The list is a representation of the writable bank's contents. -/
structure GuessState where
  remaining : Nat
  suffix : List Bool

/-- Test the cursor, decrement it, then choose and write a single bit at that address.
There is one outgoing transition per bit at a positive cursor. -/
inductive GuessStep : GuessState → GuessState → Prop
  | write (remaining : Nat) (suffix : List Bool) (bit : Bool) :
      GuessStep ⟨remaining + 1, suffix⟩ ⟨remaining, bit :: suffix⟩

/-- A finite path of write transitions, indexed by their exact number. -/
inductive GuessPath : Nat → GuessState → GuessState → Prop
  | nil (state : GuessState) : GuessPath 0 state state
  | cons {count : Nat} {first next last : GuessState} (head : GuessStep first next)
      (tail : GuessPath count next last) : GuessPath (count + 1) first last

/-- Four word instructions per write transition, and two for exiting the loop. -/
def guessWork (writes : Nat) : Nat := 4 * writes + 2

/-- A complete branch. A return from preparation costs one dispatch instruction. On success
the only nondeterministic phase is the write loop, and the verifier's full charge is included.
Starting a call passes the two bank bases, both at address zero. -/
inductive Branch {σ : Signature} (φ : σ.language.Sentence) (input : List Bool) : Run Bool → Prop
  | reject (h : (prepare σ input).value = none) :
      Branch φ input ((prepare σ input).bind fun _ => ⟨false, 1, 0⟩)
  | check {length writes : Nat} {certificate : List Bool}
      (h : (prepare σ input).value = some length)
      (path : GuessPath writes ⟨length, []⟩ ⟨0, certificate⟩) :
      Branch φ input ((prepare σ input).bind fun _ =>
        (Verifier.verify φ input certificate).charge (1 + guessWork writes) length)

/-- Acceptance is reachability of a true halting result. -/
def Accepts {σ : Signature} (φ : σ.language.Sentence) (input : List Bool) : Prop :=
  ∃ run, Branch φ input run ∧ run.value = true

/-- Uniform time bound for a complete branch on an `m`-bit size word. -/
def timeBound {σ : Signature} (φ : σ.language.Sentence) (m : Nat) : Nat :=
  let verifyFactor := (Verifier.layoutWork σ + 16) *
    (1 + (σ.symbols + 1) * (2 * formulaNodes φ + 1))
  (2 * verifyFactor + 4 * σ.symbols + 3) *
    2 ^ ((maxArity σ + quantifierDepth φ + 1) * m)

end Silmaril.Computability.FiniteSpectrum.Nondeterministic
