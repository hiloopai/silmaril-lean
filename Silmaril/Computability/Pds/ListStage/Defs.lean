module

public import Silmaril.Computability.Pds.Stage.Thms

/-!
# Machine control for length-prefixed fields

[The bit stage](../Stage/Defs.lean) gave an exact-step sequencing lemma for runs of **one**
program and a single reader. The decoder of [the encoded checker](../Checker/Defs.lean) is
made of **length-prefixed fields**: read a unary count, then read that many elements. This
module builds the machine control for that — a counted loop over a work stack, with the
number-reading stage written once and instantiated twice — and the reusable label-lifting
construction that embeds a verified run into a larger machine.

## Label lifting, with a run simulation

`Stmt.relabel f` renames the labels a statement jumps to, and
`Thms.runSteps_relabel` is the simulation: a run of the small program is a run of the big
one, **step for step** — no overhead. That is the interface for embedding a separately
written stage into a composite machine, which is what
[the machine bridge](../Machine/Defs.lean) listed as missing.

## The list-field machine

Three stacks, five labels, and the four-token coding read two bits at a time:

```
Γ inp = Bool    the input, as bits
Γ out = OutSym  the framed output: one tick per unit, one separator per element
Γ cnt = Unit    the work stack: one tick per element still to read
```

* `len1`/`len2` read the unary **length** prefix, pushing one `cnt` tick per unit, and
  continue to `loop` at the terminator;
* `loop` pops one `cnt` tick: none left means **accept**; one popped means read an element;
* `el1`/`el2` read one element's unary number, pushing one `out` tick per unit, and on the
  terminator push one `out` separator and return to `loop`.

`numFirst` and `numSecond` are the **shared statement builders**: `numSecond` takes the
stack to tick, the symbol to push, the label to loop back to, and the statement to run at the
terminator — a continuation — so the same construction serves the length prefix (ticking
`cnt`, continuing to `loop`) and the elements (ticking `out`, pushing a separator, returning
to `loop`).

## The framed output

`framed ms` is the specification of the output stack, top first: each element pushes its
ticks and then a separator, so a list `[m₁, …, mₖ]` read in order leaves

```
framed [m₁, …, mₖ] = framed [m₂, …, mₖ] ++ (sep :: replicate m₁ tick)
```

above whatever was there before. The input stack keeps the **unconsumed suffix** on success.

## The specification

`decListBits` is [the encoded decoder's](../Encode/Defs.lean) `decListWith decNat` at the
bit level: a unary count, then that many unary numbers.
`Thms.decListBits_tokensBits` proves the two agree through the coding.

**No complexity-class claim.** See
[docs/projects/computability/pds-list-stage.md](../../../../docs/projects/computability/pds-list-stage.md) for what the
machine pipeline still needs.
-/

@[expose] public section

namespace Silmaril.Computability.Pds.ListStage

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Turing

/-! ## Label lifting -/

section Lift

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ Λ' σ : Type}

/-- Rename the labels a statement jumps to. -/
def Stmt.relabel (f : Λ → Λ') : TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ' σ
  | .push k g q => .push k g (Stmt.relabel f q)
  | .peek k g q => .peek k g (Stmt.relabel f q)
  | .pop k g q => .pop k g (Stmt.relabel f q)
  | .load a q => .load a (Stmt.relabel f q)
  | .branch p q₁ q₂ => .branch p (Stmt.relabel f q₁) (Stmt.relabel f q₂)
  | .goto g => .goto fun s => f (g s)
  | .halt => .halt

/-- Rename a configuration's label. -/
def Cfg.mapLabel (f : Λ → Λ') (c : TM2.Cfg Γ Λ σ) : TM2.Cfg Γ Λ' σ where
  l := c.l.map f
  var := c.var
  stk := c.stk

/-- The big program **extends** the small one along `f`: at every lifted label it runs the
lifted statement. This is the hypothesis a composite machine discharges by construction. -/
def Extends (M : Λ → TM2.Stmt Γ Λ σ) (M' : Λ' → TM2.Stmt Γ Λ' σ) (f : Λ → Λ') : Prop :=
  ∀ l, M' (f l) = Stmt.relabel f (M l)

end Lift

/-! ## The list-field machine -/

/-- The machine's three stacks. -/
inductive Stk where
  /-- The input, as bits. -/
  | inp
  /-- The framed output. -/
  | out
  /-- The work stack: one tick per element still to read. -/
  | cnt
  deriving DecidableEq, Repr

instance : Fintype Stk where
  elems := {.inp, .out, .cnt}
  complete := by intro x; cases x <;> simp

/-- The output alphabet: a tick per unit, a separator per element. -/
inductive OutSym where
  /-- One unit of a number. -/
  | tick
  /-- The end of an element. -/
  | sep
  deriving DecidableEq, Repr

instance : Fintype OutSym where
  elems := {.tick, .sep}
  complete := by intro x; cases x <;> simp

/-- The stack alphabets. -/
@[reducible] def alph : Stk → Type
  | .inp => Bool
  | .out => OutSym
  | .cnt => Unit

instance : Fintype (alph .inp) := inferInstanceAs (Fintype Bool)

/-- The machine's state: at a pair boundary, one bit of a pair read, at a terminator, or a
verdict. -/
inductive St where
  /-- At a pair boundary. -/
  | start
  /-- The first bit of a pair has been read. -/
  | got (b : Bool)
  /-- A terminator pair has been read. -/
  | term
  /-- The field was read: accept. -/
  | accept
  /-- The input was not a well-formed field: reject. -/
  | reject
  deriving DecidableEq, Repr

instance : Fintype St where
  elems := {.start, .got false, .got true, .term, .accept, .reject}
  complete := by
    intro x
    cases x with
    | start => simp
    | got b => cases b <;> simp
    | term => simp
    | accept => simp
    | reject => simp

/-- The machine's five labels. -/
inductive Lbl where
  /-- First bit of a length-prefix pair. -/
  | len1
  /-- Second bit of a length-prefix pair. -/
  | len2
  /-- The counted loop. -/
  | loop
  /-- First bit of an element pair. -/
  | el1
  /-- Second bit of an element pair. -/
  | el2
  deriving DecidableEq, Repr

instance : Fintype Lbl where
  elems := {.len1, .len2, .loop, .el1, .el2}
  complete := by intro x; cases x <;> simp

/-- **Shared builder**: read the first bit of a pair, rejecting at the end of input. -/
def numFirst (next : Lbl) : TM2.Stmt alph Lbl St :=
  TM2.Stmt.pop .inp
    (fun _ v => match v with
      | none => .reject
      | some b => .got b)
    (TM2.Stmt.branch (fun s => s == .reject) TM2.Stmt.halt (TM2.Stmt.goto fun _ => next))

/-- **Shared builder**: read the second bit of a pair. A unit pair ticks `tgt` and loops back
to `again`; a terminator pair runs the continuation `onTerm`; anything else rejects. -/
def numSecond (tgt : Stk) (sym : alph tgt) (again : Lbl)
    (onTerm : TM2.Stmt alph Lbl St) : TM2.Stmt alph Lbl St :=
  TM2.Stmt.pop .inp
    (fun s v => match s, v with
      | .got false, some false => .start
      | .got false, some true => .term
      | _, _ => .reject)
    (TM2.Stmt.branch (fun s => s == .start)
      (TM2.Stmt.push tgt (fun _ => sym) (TM2.Stmt.goto fun _ => again))
      (TM2.Stmt.branch (fun s => s == .term) onTerm TM2.Stmt.halt))

/-- The counted loop: one `cnt` tick per element, accept when there are none left. -/
def loopStmt : TM2.Stmt alph Lbl St :=
  TM2.Stmt.pop .cnt
    (fun _ v => match v with
      | none => .accept
      | some _ => .start)
    (TM2.Stmt.branch (fun s => s == .accept) TM2.Stmt.halt (TM2.Stmt.goto fun _ => .el1))

/-- The program: the length prefix ticks the work stack, each element ticks the output stack
and then writes a separator. -/
def listProgram : Lbl → TM2.Stmt alph Lbl St
  | .len1 => numFirst .len2
  | .len2 => numSecond .cnt () .len1 (TM2.Stmt.goto fun _ => .loop)
  | .loop => loopStmt
  | .el1 => numFirst .el2
  | .el2 =>
      numSecond .out .tick .el1
        (TM2.Stmt.push .out (fun _ => OutSym.sep) (TM2.Stmt.goto fun _ => .loop))

/-- **The list-field reader, as a bundled machine.** Its input alphabet is `Bool`, so
`Turing.initList` starts it directly. -/
def listReader : FinTM2 where
  K := Stk
  k₀ := .inp
  k₁ := .out
  Γ := alph
  Λ := Lbl
  main := .len1
  σ := St
  initialState := .start
  m := listProgram

/-! ## Configurations -/

/-- The three stacks. -/
def stk3 (bs : List Bool) (o : List OutSym) (c : List Unit) : ∀ k, List (alph k)
  | .inp => bs
  | .out => o
  | .cnt => c

/-- A running configuration. -/
def cfg (s : St) (l : Lbl) (bs : List Bool) (o : List OutSym) (c : List Unit) :
    TM2.Cfg alph Lbl St where
  l := some l
  var := s
  stk := stk3 bs o c

/-- A halted configuration. -/
def hlt (s : St) (bs : List Bool) (o : List OutSym) (c : List Unit) :
    TM2.Cfg alph Lbl St where
  l := none
  var := s
  stk := stk3 bs o c

/-- The reader's answer. -/
def accepts (c : TM2.Cfg alph Lbl St) : Bool := c.var == St.accept

/-! ## The specification

`decListBits` is `Encode.decListWith Encode.decNat` at the bit level. -/

/-- Read exactly `n` unary numbers. -/
def decCountBits : Nat → List Bool → Option (List Nat × List Bool)
  | 0, bs => some ([], bs)
  | n + 1, bs =>
      match Stage.decNatBits bs with
      | none => none
      | some (m, bs') =>
          match decCountBits n bs' with
          | none => none
          | some (ms, bs'') => some (m :: ms, bs'')

/-- Read a length-prefixed list of unary numbers. -/
def decListBits (bs : List Bool) : Option (List Nat × List Bool) :=
  match Stage.decNatBits bs with
  | none => none
  | some (n, bs') => decCountBits n bs'

/-- The framed output stack of a decoded list, top first: each element's ticks under a
separator, the first element deepest. -/
def framed : List Nat → List OutSym
  | [] => []
  | m :: ms => framed ms ++ (OutSym.sep :: List.replicate m OutSym.tick)

/-- The bits of a unary number, as the coding writes them. -/
def numBits (m : Nat) : List Bool := tokensBits (encNat m)

/-- The bits of a list's elements, concatenated in order. -/
def elemsBits : List Nat → List Bool
  | [] => []
  | m :: ms => numBits m ++ elemsBits ms

/-- The exact transitions one element costs: two per bit pair, plus the loop step. -/
def elemCost (m : Nat) : Nat := 2 * m + 3

/-- The exact transitions a list's elements cost. -/
def elemsCost : List Nat → Nat
  | [] => 0
  | m :: ms => elemCost m + elemsCost ms

/-- The exact transitions the whole field costs: the length prefix, the elements, and the
final loop step. -/
def listCost (ms : List Nat) : Nat := 2 * ms.length + 2 + elemsCost ms + 1

end Silmaril.Computability.Pds.ListStage
