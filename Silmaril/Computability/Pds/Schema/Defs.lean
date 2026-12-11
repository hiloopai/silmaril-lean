module

public import Silmaril.Computability.Pds.ListStage.Thms

/-!
# Sequencing compiled fields: a real production of the encoded grammar

[The list stage](../ListStage/Defs.lean) built one length-prefixed field and the label-lifting
construction that embeds a stage into a larger machine. This module uses both to read an
**actual production** of [the encoded grammar](../Encode/Defs.lean):

```
encTarget tg = encNat tg.location ++ encListWith encNat tg.push
```

a unary number followed by a length-prefixed list — `Encode.decTarget`. The machine is the
number stage **sequenced with** the whole list-field machine, which is reused as a black box
through `ListStage.RunsTo_relabel`: not another isolated reader.

## The builders, over an arbitrary label type

`numFirstG` and `numSecondG` are [the list stage's](../ListStage/Defs.lean) builders with the
label type left free, and `cfgG`/`hltG`/`acceptsG` are its configurations likewise. The
transition lemmas for them are proved **once**, against a hypothesis of the form
`M L = numFirstG next`, so they serve any machine that contains a compiled field — the
standalone `ListStage.listReader` among them (`numFirst_eq`, `numSecond_eq`).

## The continuation convention

A compiled field is given the label to **return to**. `doneWith cont` is the continuation
statement a number field runs at its terminator: push the separator, reset the state to
`start`, and go to `cont`. All three happen inside **one** transition — `TM2.stepAux`
processes a statement tree up to the first `goto` — so sequencing costs nothing, and the next
field starts in exactly the state its own theorems assume. That is the piece that makes
`numStage_run` compose with the field machine's `listReader_run` without an adapter.

## The target reader

```
TLbl := NLbl ⊕ ListStage.Lbl
targetProgram (.inl .n1) = numFirstG (.inl .n2)
targetProgram (.inl .n2) = numSecondG .out .tick (.inl .n1) (doneWith (.inr .len1))
targetProgram (.inr l)   = Stmt.relabel Sum.inr (ListStage.listProgram l)
```

The second summand is the list-field machine verbatim, so `Extends listProgram targetProgram
Sum.inr` holds by construction and every field theorem transfers step for step. The output
stack is the same serialization: reading the location pushes its ticks and a separator, then
the field pushes `framed push` on top, so the whole production leaves

```
framed push ++ (sep :: replicate location tick) = framed (location :: push)
```

**No complexity-class claim.** See
[docs/projects/computability/pds-field-schema.md](../../../../docs/projects/computability/pds-field-schema.md) for the
typed interface a full schema compiler would need and what is verified here.
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Schema

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.ListStage
open Turing

/-! ## The builders and configurations, over an arbitrary label type -/

section Generic

variable {Λ : Type}

/-- Read the first bit of a pair, rejecting at the end of input. -/
def numFirstG (next : Λ) : TM2.Stmt alph Λ St :=
  TM2.Stmt.pop .inp
    (fun _ v => match v with
      | none => .reject
      | some b => .got b)
    (TM2.Stmt.branch (fun s => s == .reject) TM2.Stmt.halt (TM2.Stmt.goto fun _ => next))

/-- Read the second bit of a pair: a unit pair ticks `tgt` and loops back to `again`, a
terminator pair runs `onTerm`, anything else rejects. -/
def numSecondG (tgt : Stk) (sym : alph tgt) (again : Λ)
    (onTerm : TM2.Stmt alph Λ St) : TM2.Stmt alph Λ St :=
  TM2.Stmt.pop .inp
    (fun s v => match s, v with
      | .got false, some false => .start
      | .got false, some true => .term
      | _, _ => .reject)
    (TM2.Stmt.branch (fun s => s == .start)
      (TM2.Stmt.push tgt (fun _ => sym) (TM2.Stmt.goto fun _ => again))
      (TM2.Stmt.branch (fun s => s == .term) onTerm TM2.Stmt.halt))

/-- **The continuation a number field runs at its terminator**: write the separator, reset the
state, and go to `cont` — all in one transition. -/
def doneWith (cont : Λ) : TM2.Stmt alph Λ St :=
  TM2.Stmt.push .out (fun _ => OutSym.sep)
    (TM2.Stmt.load (fun _ => St.start) (TM2.Stmt.goto fun _ => cont))

/-- A running configuration over an arbitrary label type. -/
def cfgG (s : St) (l : Λ) (bs : List Bool) (o : List OutSym) (c : List Unit) :
    TM2.Cfg alph Λ St where
  l := some l
  var := s
  stk := stk3 bs o c

/-- A halted configuration over an arbitrary label type. -/
def hltG (s : St) (bs : List Bool) (o : List OutSym) (c : List Unit) :
    TM2.Cfg alph Λ St where
  l := none
  var := s
  stk := stk3 bs o c

/-- The answer. -/
def acceptsG (c : TM2.Cfg alph Λ St) : Bool := c.var == St.accept

end Generic

/-! ## The target reader -/

/-- The labels of the location stage. -/
inductive NLbl where
  /-- First bit of a pair. -/
  | n1
  /-- Second bit of a pair. -/
  | n2
  deriving DecidableEq, Repr

instance : Fintype NLbl where
  elems := {.n1, .n2}
  complete := by intro x; cases x <;> simp

/-- The composite machine's labels: the location stage, then the list field's own. -/
abbrev TLbl := NLbl ⊕ Lbl

/-- The program: a number field whose continuation is the list field's entry label, and the
list field verbatim. -/
def targetProgram : TLbl → TM2.Stmt alph TLbl St
  | .inl .n1 => numFirstG (Sum.inl NLbl.n2)
  | .inl .n2 => numSecondG .out .tick (Sum.inl NLbl.n1) (doneWith (Sum.inr Lbl.len1))
  | .inr l => Stmt.relabel Sum.inr (listProgram l)

/-- **The target reader, as a bundled machine.** Its input alphabet is `Bool`, so
`Turing.initList` starts it directly. -/
def targetReader : FinTM2 where
  K := Stk
  k₀ := .inp
  k₁ := .out
  Γ := alph
  Λ := TLbl
  main := Sum.inl .n1
  σ := St
  initialState := .start
  m := targetProgram

/-! ## The specification

`decTargetBits` is `Encode.decTarget` at the bit level: a unary number, then a
length-prefixed list of unary numbers. `Thms.decTargetBits_tokensBits` proves they agree
through the coding. -/

/-- Read a rule target from a bit string. -/
def decTargetBits (bs : List Bool) : Option ((Nat × List Nat) × List Bool) :=
  match Stage.decNatBits bs with
  | none => none
  | some (loc, bs') =>
      match decListBits bs' with
      | none => none
      | some (push, bs'') => some ((loc, push), bs'')

/-- The exact transitions a target costs: the location's pairs and its terminator, then the
whole field. -/
def targetCost (loc : Nat) (push : List Nat) : Nat := 2 * loc + 2 + listCost push

/-- The bits of a target, as the coding writes them. -/
def targetBits (loc : Nat) (push : List Nat) : List Bool :=
  numBits loc ++ (numBits push.length ++ elemsBits push)

end Silmaril.Computability.Pds.Schema
