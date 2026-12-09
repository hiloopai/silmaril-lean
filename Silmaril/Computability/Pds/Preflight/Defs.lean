module

public import Silmaril.Computability.Pds.Clause.Defs
public import Silmaril.Computability.Pds.Pack.Defs
public import Silmaril.Computability.Pds.ListStage.Defs
import Mathlib.Data.Fintype.Sum

/-!
# A preflight: the whole semantic validator in front of a downstream machine

[The validator](../Clause/Defs.lean) `Clause.clProgram` decides `Checker.valid` of the decoded
query on every bit string. When it accepts, it halts with the bits it was given back on the
input stack, the echo empty and every counter clear (`Clause.clReady`). This module turns that
halt into a **handover**. A downstream machine is entered at that point and starts on exactly
those stacks.

## The splice

Only one statement changes. At `.sw .s18 .acc`, where `clProgram` runs `acceptStmt` (load
`accept`, halt), the preflight instead loads `start` and jumps to the downstream machine's entry
label. That is still one transition, so on an accepted input the preflight reaches the
downstream entry in **exactly** as many transitions as the validator takes to accept. Every
other validator label runs `clProgram`'s own statement: syntax rejection, each semantic pass's
rejection and the trailing-bits rejection all halt as before, in `reject`, with the same
transition counts.

## Compatible downstream machines

A `Downstream` machine runs on the grammar's stacks (input, echo and counters, alphabet
`Grammar.alph`) **plus** stacks of its own, indexed by `J` with alphabets `Δ`. Its state type is
the grammar's `St`. The composite's stacks are `Stk ⊕ J` with `Wire.extAlph alph Δ`. The
validator runs on the `inl` summand through `Wire.extStmt` and never touches the downstream
stacks. The downstream machine runs unchanged on the whole family under the `inr` labels
(`ListStage.Stmt.relabel`). So the input, echo and counter stacks are shared rather than copied,
and the only stacks added are the downstream machine's own.

`packDown` is [the packer](../Pack/Defs.lean) as such a machine. Its stacks are already
`Stk ⊕ Dst` with `palph = extAlph alph (fun _ => WSym)`, and its state is `St`. Neither
`Pack` nor the validator is edited.
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Preflight

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Clause
open Silmaril.Computability.Pds.Wire
open Silmaril.Computability.Pds.ListStage (Stmt.relabel Cfg.mapLabel)
open Turing

/-- A machine that can run after the validator: it shares the grammar's stacks and state type,
and adds stacks `J` of its own. -/
structure Downstream where
  /-- The machine's own extra stacks. -/
  J : Type
  [jDec : DecidableEq J]
  [jFin : Fintype J]
  /-- Their alphabets. -/
  Δ : J → Type
  /-- The machine's labels. -/
  Λ : Type
  [ΛFin : Fintype Λ]
  /-- The machine. -/
  m : Λ → TM2.Stmt (extAlph alph Δ) Λ St
  /-- Where it starts. -/
  entry : Λ

attribute [instance] Downstream.jDec Downstream.jFin Downstream.ΛFin

/-- The validator's one success label: where `clProgram` runs `acceptStmt`. -/
def accLabel : QLbl := .sw .s18 .acc

/-- No records on the downstream stacks. -/
def noExt (D : Downstream) : ∀ j : D.J, List (D.Δ j) := fun _ => []

/-- **The preflight program.** The validator's statements on the grammar stacks, except that the
success halt is a jump to the downstream entry, and then the downstream machine. -/
def preProgram (D : Downstream) : QLbl ⊕ D.Λ → TM2.Stmt (extAlph alph D.Δ) (QLbl ⊕ D.Λ) St
  | .inl l =>
    if l = accLabel then .load (fun _ => .start) (.goto fun _ => .inr D.entry)
    else extStmt D.Δ (Stmt.relabel Sum.inl (clProgram l))
  | .inr l => Stmt.relabel Sum.inr (D.m l)

/-- The preflight as a finite TM2 whose input alphabet is `Bool`. -/
def preflight (D : Downstream) : FinTM2 where
  K := Stk ⊕ D.J
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ := extAlph alph D.Δ
  Λ := QLbl ⊕ D.Λ
  main := .inl (.lst .states .l1)
  σ := St
  initialState := .start
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := preProgram D

/-- A validator configuration, seen in the preflight: labels on the left, downstream stacks
empty. -/
def vcfg (D : Downstream) (c : TM2.Cfg alph QLbl St) : TM2.Cfg (extAlph alph D.Δ) (QLbl ⊕ D.Λ) St :=
  extCfg (noExt D) (Cfg.mapLabel Sum.inl c)

/-- The downstream machine's entry configuration on the restored bits: the bits on the input
stack, the echo, every counter and every downstream stack empty, in state `start`. -/
def entryCfg (D : Downstream) (bs : List Bool) : TM2.Cfg (extAlph alph D.Δ) D.Λ St :=
  extCfg (noExt D) (cfg .start D.entry bs [] noCtr)

/-- A downstream configuration, seen in the preflight: labels on the right. -/
def dcfg (D : Downstream) (c : TM2.Cfg (extAlph alph D.Δ) D.Λ St) :
    TM2.Cfg (extAlph alph D.Δ) (QLbl ⊕ D.Λ) St :=
  Cfg.mapLabel Sum.inr c

/-- **The packer as a downstream machine.** -/
def packDown : Downstream where
  J := Pack.Dst
  Δ := fun _ => Store.WSym
  Λ := Pack.PLbl
  m := Pack.packProgram
  entry := Pack.packEntry

end Silmaril.Computability.Pds.Preflight

end
