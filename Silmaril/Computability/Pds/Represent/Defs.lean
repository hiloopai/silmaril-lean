module

public import Silmaril.Computability.Complexity.Defs
public import Silmaril.Computability.UniformHaltingClock.Initialization.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
# Raw bit lists as natural numbers, and a finite-stack input wrapper

`Complexity.EXPTIME encoding` quantifies over languages of **natural numbers**, and a
`UniformHaltingClock.Program` is started on `Turing.initList` of `encoding.word n`. For the
binary encoding that word is `Nat.bits n`, least significant bit first, and `Nat.bits` is not
onto `List Bool`: its words never end in `false`, and the empty word belongs to `0`. A machine
written against **arbitrary raw bit lists** — the PDS raw parser and packer, for instance — therefore
needs a representation bridge before any class statement is about it.

## The representation: a final `true` sentinel

`encodeBits bs` is the number whose `Nat.bits` is `bs ++ [true]`. Appending one `true` at the
most significant end makes every raw list a canonical binary word, so the coding is lossless
and the word grows by exactly one bit. Every positive number is in the image; `0` is the only
number that is not. `decodeBits` inverts it, answering `none` at `0`.

`natLanguage L` is the language of numbers that represent a member of `L`. `0` is never a
member: it represents no raw list.

## The interface for a raw machine

`RawReturns p bs result steps` is `Program.Returns` with the encoding replaced by the raw list:
the program is started from `Turing.initList p.tm (bs.map p.inputSymbol)` itself.
`HasRawTimeDecider kind L` is `HasTimeDecider` in that form, with the clock measured in the raw
length `bs.length`. This is the whole remaining contract for a raw machine: one fixed finite
TM2 program, a clock of the given kind, and an exact Boolean answer on **every** raw list.

## The wrapper

`wrap p` prefixes `p` with a three-phase `Initialization.Setup`. Its statements are actual TM2
statements over one extra scratch stack of the input alphabet:

* `down` pops the input one symbol per transition onto the scratch stack, reversing it, and on
  the empty input goes to `drop`;
* `drop` pops the top of the scratch stack — the sentinel, which was the last input symbol — and
  goes to `up`; when the scratch stack is empty the input was `0`, and `drop` **halts**;
* `up` moves the scratch stack back onto the input stack, restoring the raw order, and on the
  empty scratch stack arms the answer and jumps to `p`'s `main`.

The wrapper's memory is the last popped symbol and an **armed** flag. Its answer is
`armed && p.answer`, so the halt in `drop` answers `false` whatever `p.answer` says about the
initial state, and after the jump the answer is exactly `p`'s. Every body statement is lifted
by `Initialization.Setup.liftStmt`, whose transition-for-transition simulation is already
proved (`Setup.step_embed`).
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Represent

open Silmaril.Computability
open Silmaril.Computability.UniformHaltingClock
open Silmaril.Computability.UniformHaltingClock.Initialization

/-! ## The representation -/

/-- The number whose least-significant-first binary word is `bs ++ [true]`. -/
def encodeBits : List Bool → Nat
  | [] => 1
  | b :: bs => Nat.bit b (encodeBits bs)

/-- The raw list a number represents: its binary word without the final sentinel. `0`
represents nothing. -/
def decodeBits (n : Nat) : Option (List Bool) :=
  if n = 0 then none else some n.bits.dropLast

/-- The numbers representing members of a raw language. -/
def natLanguage (L : List Bool → Prop) : Complexity.Language :=
  fun n => ∃ bs, encodeBits bs = n ∧ L bs

/-! ## The raw machine interface -/

/-- A first halt after exactly `steps` transitions with the given answer, started on the raw
list `bs` itself. -/
def RawReturns (p : Program) (bs : List Bool) (result : Bool) (steps : Nat) : Prop :=
  ∃ final, p.Path steps (Turing.initList p.tm (bs.map p.inputSymbol)) final ∧
    p.tm.step final = none ∧ p.answer final.var = result

/-- One fixed program decides `L` on every raw list within one clock of the raw length. -/
def HasRawTimeDecider (kind : ClockKind) (L : List Bool → Prop) : Prop :=
  ∃ program : Program, ∃ clock : PolynomialClock, ∀ bs, ∃ result steps,
    RawReturns program bs result steps ∧ steps ≤ kind.budget clock bs.length ∧
    (result = true ↔ L bs)

/-! ## The wrapper -/

/-- The wrapper's three phases. -/
inductive Phase where
  | down
  | drop
  | up
  deriving DecidableEq

instance : Fintype Phase where
  elems := {.down, .drop, .up}
  complete := by intro x; cases x <;> simp

/-- Strip the final sentinel, then run the body. Memory: the last popped symbol and whether the
answer is armed. -/
def stripSetup (p : Program) : Setup p where
  Scratch := p.tm.Γ p.tm.k₀
  scratchFinite := p.finiteAlphabet p.tm.k₀
  Memory := Option (p.tm.Γ p.tm.k₀) × Bool
  memoryFinite := letI := p.finiteAlphabet p.tm.k₀; inferInstance
  initialMemory := (none, false)
  Phase := Phase
  phaseFinite := inferInstance
  entry := .down
  statement :=
    let read := fun (v : p.tm.σ × (Option (p.tm.Γ p.tm.k₀) × Bool)) x => (v.1, (x, v.2.2))
    let present := fun (v : p.tm.σ × (Option (p.tm.Γ p.tm.k₀) × Bool)) => v.2.1.isSome
    let symbol := fun (v : p.tm.σ × (Option (p.tm.Γ p.tm.k₀) × Bool)) =>
      v.2.1.getD (p.inputSymbol false)
    let arm := fun (v : p.tm.σ × (Option (p.tm.Γ p.tm.k₀) × Bool)) => (v.1, ((none : Option _), true))
    let input : Option p.tm.K := some p.tm.k₀
    fun
    | .down =>
      .pop input read
        (.branch present (.push none symbol (.goto fun _ => .inl .down)) (.goto fun _ => .inl .drop))
    | .drop =>
      .pop none read (.branch present (.goto fun _ => .inl .up) .halt)
    | .up =>
      .pop none read
        (.branch present (.push input symbol (.goto fun _ => .inl .up))
          (.load arm (.goto fun _ => .inr p.tm.main)))

/-- The compiled input wrapper: the stripping phases, then `p`, answering `p`'s answer only once
armed. -/
def wrap (p : Program) : Program :=
  { (stripSetup p).program with answer := fun v => v.2.2 && p.answer v.1 }

/-- The setup steps the wrapper spends before the body on a raw list of length `m`: `m + 2`
in `down`, one in `drop`, `m + 1` in `up`. -/
def stripCost (m : Nat) : Nat := 2 * m + 4

end Silmaril.Computability.Pds.Represent

end
