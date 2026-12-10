module

public import Silmaril.Computability.Pds.Schema.Thms

/-!
# A verified compiler for the encoded grammar's schema

[The field schema](../Schema/Defs.lean) read one production by hand-wiring a number field to
the list-field machine. This module replaces the hand-wiring with a **compiler** for the
fixed, non-recursive schema [the encoded grammar](../Encode/Defs.lean) is built from:

```
unary                    encNat
tag α β                  encState: `l` then α, or `r` then β
product α β              concatenation, as in encTarget / encRule / encEdge
list α                   encListWith: a unary count, then that many compiled α
```

Each shape compiles to statements over the **ambient** label type, and what it provides is
packaged in two halves: a `Field` record — a specification on bits, an encoder, a transition
cost, an entry and an exit label, and the counter stacks it uses — and `Valid M F`, the four
machine-level obligations: soundness, a cost bound, an exact success run to the exit, and
rejection. The four shape combinators build `Field`s here, and
[the header](Thms.lean) carries validity across each of them, so a production is assembled
from its shape and its theorems come with it.

## Counter stacks, one per nesting depth

A list counts its remaining elements on a unary stack. Nested lists need **distinct** stacks,
or an inner loop would pop the outer count and never see its own end; the schema is fixed and
shallow, so a finite family `Ctr` of counters suffices (three for the whole query grammar:
the query's lists, a rule's target list, a target's push list). `Field.uses` records which
counters a field touches, `listC` requires its own counter to be unused by its element, and
every field's run theorem **preserves** all counters. That is the whole frame discipline —
no dynamic counter-frame invariant is needed.

## The output stack: consumed bits, reversed

Every field echoes the bits it consumes onto the output stack, so a run leaves
`(enc a).reverse ++ o` there and nothing else, and `Valid.sound` gives
`bs = enc a ++ rest`. The denotation is therefore the specification itself: what is on the
output stack, reversed, is a string the field's own decoder maps to the value it read. The
unread suffix is preserved on the input stack, and the counters come back as they were, which
is what a later validation pass needs.

## The complete-input policy

`finishStmt` is the top-level continuation: pop the input stack once — empty means **accept**,
anything left means **reject**. So a top-level machine accepts exactly the bit strings that
are a complete encoding with nothing left over, which is what `Encode.decQuery` demands. Odd
and truncated strings fail inside a pair read and reject there.

**No complexity-class claim.** This compiles and verifies *reading*; it does not validate a
query, does not solve reachability, and proves nothing about any complexity class. See
[docs/projects/computability/pds-grammar-compiler.md](../../../../docs/projects/computability/pds-grammar-compiler.md).
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Grammar

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Turing

/-! ## Stacks and states -/

/-- The counter stacks: one per nesting depth of the schema. Three are enough for the whole
query grammar — its own lists, a rule's target list, a target's push list. -/
inductive Ctr where
  /-- Depth zero: a top-level list. -/
  | c0
  /-- Depth one: a list inside a top-level list's element. -/
  | c1
  /-- Depth two: a list inside that. -/
  | c2
  /-- Work stack: a key index, as a tally. -/
  | key
  /-- Work stack: the key's tag — empty for `l`, one tick for `r`. -/
  | keyTag
  /-- Work stack: the current item's index. -/
  | item
  /-- Work stack: the current item's tag. -/
  | itemTag
  /-- Work stack: a copy of the key, to compare against. -/
  | aux
  /-- Work stack: a copy of the key's tag. -/
  | auxTag
  /-- Work stack: a copy of the key, to restore it from. -/
  | bak
  /-- Work stack: a copy of the key's tag, to restore it from. -/
  | bakTag
  /-- Work stack: nonempty once a match has been found. -/
  | flag
  /-- Work stack: how many items of a list a repeated check has already processed. -/
  | idx
  /-- Work stack: the countdown of items to skip in the current round. -/
  | skip
  /-- Work stack: scratch for duplicating the round index. -/
  | bk3
  /-- Work stack: a **second** index, for a check that walks two lists at once. -/
  | ix2
  /-- Work stack: a cursor into the inner list such a check walks in lockstep. -/
  | cur
  deriving DecidableEq, Repr

instance : Fintype Ctr where
  elems := {.c0, .c1, .c2, .key, .keyTag, .item, .itemTag, .aux, .auxTag, .bak, .bakTag,
    .flag, .idx, .skip, .bk3, .ix2, .cur}
  complete := by intro x; cases x <;> simp

/-- The machine's stacks: the input, the echoed output, and the counter and work stacks. The
first three counters carry the grammar's nesting depths; the rest are the work stacks
[the validator](../Work/Defs.lean) uses. -/
inductive Stk where
  /-- The input, as bits. -/
  | inp
  /-- The output: the consumed bits, reversed. -/
  | out
  /-- A counter stack. -/
  | ctr (d : Ctr)
  deriving DecidableEq, Repr

instance : Fintype Stk where
  elems := (Finset.univ.image Stk.ctr) ∪ {Stk.inp, Stk.out}
  complete := by
    intro x
    cases x with
    | inp => simp
    | out => simp
    | ctr d => simp only [Finset.mem_union, Finset.mem_image]; exact Or.inl ⟨d, by simp⟩

/-- The stack alphabets: bits in, bits out, ticks on the counters. -/
@[reducible] def alph : Stk → Type
  | .inp => Bool
  | .out => Bool
  | .ctr _ => Unit

instance : Fintype (alph .inp) := inferInstanceAs (Fintype Bool)

/-- The machine's state: at a pair boundary, one bit of a pair in hand, at a terminator, or a
verdict. -/
inductive St where
  /-- At a pair boundary. -/
  | start
  /-- The first bit of a pair has been read. -/
  | got (b : Bool)
  /-- The pair just read was a terminator or a right tag. -/
  | term
  /-- Accept. -/
  | accept
  /-- Reject. -/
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

/-- The stacks, as a family. -/
def stks (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit) : ∀ k, List (alph k)
  | .inp => bs
  | .out => o
  | .ctr d => cs d

/-- A running configuration. -/
def cfg {Λ : Type} (s : St) (l : Λ) (bs : List Bool) (o : List Bool)
    (cs : Ctr → List Unit) : TM2.Cfg alph Λ St where
  l := some l
  var := s
  stk := stks bs o cs

/-- A halted configuration. -/
def hlt {Λ : Type} (s : St) (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit) :
    TM2.Cfg alph Λ St where
  l := none
  var := s
  stk := stks bs o cs

/-- The answer. -/
def accepts {Λ : Type} (c : TM2.Cfg alph Λ St) : Bool := c.var == St.accept

/-- No counters. -/
def noCtr : Ctr → List Unit := fun _ => []

/-! ## The statements the compiler emits -/

section Stmts

variable {Λ : Type}

/-- Read the first bit of a pair, echo it, and continue; reject at the end of input. -/
def pairFirst (next : Λ) : TM2.Stmt alph Λ St :=
  TM2.Stmt.pop .inp
    (fun _ v => match v with
      | none => .reject
      | some b => .got b)
    (TM2.Stmt.branch (fun s => s == .reject) TM2.Stmt.halt
      (TM2.Stmt.push .out (fun s => match s with | .got b => b | _ => false)
        (TM2.Stmt.goto fun _ => next)))

/-- The second bit of a unary pair, with nothing to tick: `00` echoes and loops back to
`again`, `01` echoes, resets the state and goes to `cont`, anything else rejects. -/
def numSecond (again cont : Λ) : TM2.Stmt alph Λ St :=
  TM2.Stmt.pop .inp
    (fun s v => match s, v with
      | .got false, some false => .start
      | .got false, some true => .term
      | _, _ => .reject)
    (TM2.Stmt.branch (fun s => s == .start)
      (TM2.Stmt.push .out (fun _ => false) (TM2.Stmt.goto fun _ => again))
      (TM2.Stmt.branch (fun s => s == .term)
        (TM2.Stmt.push .out (fun _ => true)
          (TM2.Stmt.load (fun _ => St.start) (TM2.Stmt.goto fun _ => cont)))
        TM2.Stmt.halt))

/-- The second bit of a unary pair that **ticks counter `d`**: this is a list's length
prefix. -/
def numSecondCtr (d : Ctr) (again cont : Λ) : TM2.Stmt alph Λ St :=
  TM2.Stmt.pop .inp
    (fun s v => match s, v with
      | .got false, some false => .start
      | .got false, some true => .term
      | _, _ => .reject)
    (TM2.Stmt.branch (fun s => s == .start)
      (TM2.Stmt.push .out (fun _ => false)
        (TM2.Stmt.push (.ctr d) (fun _ => ()) (TM2.Stmt.goto fun _ => again)))
      (TM2.Stmt.branch (fun s => s == .term)
        (TM2.Stmt.push .out (fun _ => true)
          (TM2.Stmt.load (fun _ => St.start) (TM2.Stmt.goto fun _ => cont)))
        TM2.Stmt.halt))

/-- The counted loop on counter `d`: one tick popped dispatches the element at `el`, no ticks
left resets the state and goes to `cont`. -/
def loopCtr (d : Ctr) (el cont : Λ) : TM2.Stmt alph Λ St :=
  TM2.Stmt.pop (.ctr d)
    (fun _ v => match v with
      | none => .accept
      | some _ => .start)
    (TM2.Stmt.branch (fun s => s == .accept)
      (TM2.Stmt.load (fun _ => St.start) (TM2.Stmt.goto fun _ => cont))
      (TM2.Stmt.goto fun _ => el))

/-- The second bit of a **tag** pair: `10` is the left branch, `11` the right, anything else
rejects. -/
def tagSecond (left right : Λ) : TM2.Stmt alph Λ St :=
  TM2.Stmt.pop .inp
    (fun s v => match s, v with
      | .got true, some false => .start
      | .got true, some true => .term
      | _, _ => .reject)
    (TM2.Stmt.branch (fun s => s == .start)
      (TM2.Stmt.push .out (fun _ => false) (TM2.Stmt.goto fun _ => left))
      (TM2.Stmt.branch (fun s => s == .term)
        (TM2.Stmt.push .out (fun _ => true)
          (TM2.Stmt.load (fun _ => St.start) (TM2.Stmt.goto fun _ => right)))
        TM2.Stmt.halt))

/-- **The complete-input policy**: accept iff the input stack is empty. -/
def finishStmt : TM2.Stmt alph Λ St :=
  TM2.Stmt.pop .inp
    (fun _ v => match v with
      | none => .accept
      | some _ => .reject)
    TM2.Stmt.halt

end Stmts

/-! ## What a compiled field is, and what makes it valid -/

/-- **A compiled field's data**: a specification on bits, an encoder, an exact transition
cost, an entry and an exit label, and the counter stacks it touches. -/
structure Field (Λ : Type) (α : Type) where
  /-- What the field reads, as a function of the bits. -/
  spec : List Bool → Option (α × List Bool)
  /-- The encoder the specification inverts. -/
  enc : α → List Bool
  /-- The exact transitions a value costs. -/
  cost : α → Nat
  /-- Where the field starts. -/
  entry : Λ
  /-- Where it goes when it has read a value. -/
  exit : Λ
  /-- The counters it touches. -/
  uses : Ctr → Bool

/-- **What makes a compiled field valid for a machine**: parsing determines the consumed
bits, the cost is linear in them, a successful read runs to the exit label in state `start`
leaving the consumed bits reversed on the output stack with the suffix unread and the counters
restored, and a failing read halts in `reject` within a linear bound. -/
structure Valid {Λ : Type} (M : Λ → TM2.Stmt alph Λ St) {α : Type} (F : Field Λ α) : Prop where
  /-- Parsing determines the consumed bits. -/
  sound : ∀ (a : α) (bs rest : List Bool), F.spec bs = some (a, rest) → bs = F.enc a ++ rest
  /-- The cost is linear in the bits consumed. -/
  cost_le : ∀ a : α, F.cost a ≤ 2 * (F.enc a).length
  /-- **The success run.** -/
  run : ∀ (a : α) (bs rest : List Bool) (o : List Bool) (cs : Ctr → List Unit),
    F.spec bs = some (a, rest) → (∀ d, F.uses d = true → cs d = []) →
      RunsTo M (F.cost a) (cfg .start F.entry bs o cs)
        (cfg .start F.exit rest ((F.enc a).reverse ++ o) cs)
  /-- **Rejection**, within `2 * |bits| + 2` transitions. -/
  rej : ∀ (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit),
    F.spec bs = none → (∀ d, F.uses d = true → cs d = []) →
      ∃ (j : Nat) (bs' : List Bool) (o' : List Bool) (cs' : Ctr → List Unit),
        j ≤ 2 * bs.length + 2 ∧
          RunsTo M j (cfg .start F.entry bs o cs) (hlt .reject bs' o' cs')

/-! ## The data the combinators compute

Specifications, encoders and costs, separately from the machine, so the statements below are
about concrete functions. -/

section Data

variable {α β : Type}

/-- A unary number, on bits. -/
def specNum : List Bool → Option (Nat × List Bool) := Stage.decNatBits

/-- The bits of a unary number. -/
def encNum (m : Nat) : List Bool := ListStage.numBits m

/-- A unary number's exact cost: two transitions per pair. -/
def costNum (m : Nat) : Nat := 2 * m + 2

/-- One field after another. -/
def prodSpec (A : List Bool → Option (α × List Bool))
    (B : List Bool → Option (β × List Bool)) : List Bool → Option ((α × β) × List Bool) :=
  fun bs =>
    match A bs with
    | none => none
    | some (a, bs') =>
        match B bs' with
        | none => none
        | some (b, bs'') => some ((a, b), bs'')

/-- The encoder of a product. -/
def encProd (ea : α → List Bool) (eb : β → List Bool) : α × β → List Bool :=
  fun p => ea p.1 ++ eb p.2

/-- The cost of a product. -/
def costProd (ca : α → Nat) (cb : β → Nat) : α × β → Nat := fun p => ca p.1 + cb p.2

/-- A tagged branch: `10` then the left field, `11` then the right. -/
def tagSpec (A : List Bool → Option (α × List Bool))
    (B : List Bool → Option (β × List Bool)) : List Bool → Option ((α ⊕ β) × List Bool)
  | true :: false :: bs => (A bs).map fun p => (Sum.inl p.1, p.2)
  | true :: true :: bs => (B bs).map fun p => (Sum.inr p.1, p.2)
  | _ => none

/-- The encoder of a tagged branch. -/
def encTag (ea : α → List Bool) (eb : β → List Bool) : α ⊕ β → List Bool
  | .inl a => [true, false] ++ ea a
  | .inr b => [true, true] ++ eb b

/-- The cost of a tagged branch: the tag pair, then the branch. -/
def costTag (ca : α → Nat) (cb : β → Nat) : α ⊕ β → Nat
  | .inl a => 2 + ca a
  | .inr b => 2 + cb b

/-- Read exactly `n` elements. -/
def decCountB (D : List Bool → Option (α × List Bool)) :
    Nat → List Bool → Option (List α × List Bool)
  | 0, bs => some ([], bs)
  | n + 1, bs =>
      match D bs with
      | none => none
      | some (a, bs') =>
          match decCountB D n bs' with
          | none => none
          | some (as, bs'') => some (a :: as, bs'')

/-- A length-prefixed list of compiled elements. -/
def decListB (D : List Bool → Option (α × List Bool)) (bs : List Bool) :
    Option (List α × List Bool) :=
  match Stage.decNatBits bs with
  | none => none
  | some (n, bs') => decCountB D n bs'

/-- The encoder of a list. -/
def encListB (e : α → List Bool) (as : List α) : List Bool :=
  encNum as.length ++ as.flatMap e

/-- The elements' cost: each element plus the loop step that dispatched it. -/
def elemsCost (c : α → Nat) : List α → Nat
  | [] => 0
  | a :: as => (c a + 1) + elemsCost c as

/-- A list's exact cost: the length prefix, the elements, and the loop step that ends it. -/
def costListB (c : α → Nat) (as : List α) : Nat :=
  2 * as.length + 2 + elemsCost c as + 1

/-- **The complete-input language of a specification**: the bits it reads entirely. -/
def completeOf (S : List Bool → Option (α × List Bool)) (bs : List Bool) : Bool :=
  match S bs with
  | some (_, []) => true
  | _ => false

/-- No counters. -/
def usesNone : Ctr → Bool := fun _ => false

/-- The counters of two fields. -/
def usesOr (f g : Ctr → Bool) : Ctr → Bool := fun x => f x || g x

/-- A list's counters: its own, and its element's. -/
def usesAdd (d : Ctr) (f : Ctr → Bool) : Ctr → Bool := fun x => (x == d) || f x

end Data

/-! ## The shapes, as field data

Four combinators on `Field`s: the machine-level obligations are discharged separately
(`Thms.unaryF_valid` and friends), so the data a production is built from stays readable. -/

section Shapes

variable {Λ : Type} {α β : Type}

/-- **The unary atom.** -/
def unaryF (L1 cont : Λ) : Field Λ Nat where
  spec := specNum
  enc := encNum
  cost := costNum
  entry := L1
  exit := cont
  uses := usesNone

/-- **The sequential product.** -/
def prodF (A : Field Λ α) (B : Field Λ β) : Field Λ (α × β) where
  spec := prodSpec A.spec B.spec
  enc := encProd A.enc B.enc
  cost := costProd A.cost B.cost
  entry := A.entry
  exit := B.exit
  uses := usesOr A.uses B.uses

/-- **The tagged branch**, entered at the tag pair's first label. -/
def tagF (A : Field Λ α) (B : Field Λ β) (T1 : Λ) : Field Λ (α ⊕ β) where
  spec := tagSpec A.spec B.spec
  enc := encTag A.enc B.enc
  cost := costTag A.cost B.cost
  entry := T1
  exit := A.exit
  uses := usesOr A.uses B.uses

/-- **The counted list** over a compiled element, on counter `d`. -/
def listF (E : Field Λ α) (d : Ctr) (l1 cont : Λ) : Field Λ (List α) where
  spec := decListB E.spec
  enc := encListB E.enc
  cost := costListB E.cost
  entry := l1
  exit := cont
  uses := usesAdd d E.uses

/-- The bit strings a field reads **entirely**. -/
def langOf (F : Field Λ α) : List Bool → Bool := completeOf F.spec

end Shapes

/-! ## The rule production

```
rule   = unary × unary × list target
target = unary × list unary
```

the shape of [`Encode.encRule`](../Encode/Defs.lean), with the target list on counter `c0` and
each target's push list on counter `c1`. -/

/-- A target, on bits: a location and a replacement word. -/
def specTarget : List Bool → Option ((Nat × List Nat) × List Bool) :=
  prodSpec specNum (decListB specNum)

/-- The encoder of a target. -/
def encTargetB : Nat × List Nat → List Bool := encProd encNum (encListB encNum)

/-- The cost of a target. -/
def costTargetB : Nat × List Nat → Nat := costProd costNum (costListB costNum)

/-- A rule, on bits: a source, a popped symbol, and a list of targets. -/
def specRule : List Bool → Option ((Nat × (Nat × List (Nat × List Nat))) × List Bool) :=
  prodSpec specNum (prodSpec specNum (decListB specTarget))

/-- The encoder of a rule. -/
def encRuleB : Nat × (Nat × List (Nat × List Nat)) → List Bool :=
  encProd encNum (encProd encNum (encListB encTargetB))

/-- The cost of a rule. -/
def costRuleB : Nat × (Nat × List (Nat × List Nat)) → Nat :=
  costProd costNum (costProd costNum (costListB costTargetB))

/-- **The language of the rule machine**: the bit strings that are a complete encoding of a
rule, with nothing left over. -/
def ruleLang : List Bool → Bool := completeOf specRule

/-- The rule machine's labels: two per number field, three per list, and the finish. -/
inductive RLbl where
  /-- The source number, first bit. -/
  | src1
  /-- The source number, second bit. -/
  | src2
  /-- The popped symbol, first bit. -/
  | pop1
  /-- The popped symbol, second bit. -/
  | pop2
  /-- The target list's length, first bit. -/
  | tl1
  /-- The target list's length, second bit. -/
  | tl2
  /-- The target list's loop. -/
  | tloop
  /-- A target's location, first bit. -/
  | loc1
  /-- A target's location, second bit. -/
  | loc2
  /-- A target's push list's length, first bit. -/
  | pl1
  /-- A target's push list's length, second bit. -/
  | pl2
  /-- A target's push list's loop. -/
  | ploop
  /-- A push-list element, first bit. -/
  | pu1
  /-- A push-list element, second bit. -/
  | pu2
  /-- The finish: accept iff the input is exhausted. -/
  | done
  deriving DecidableEq, Repr

instance : Fintype RLbl where
  elems := {.src1, .src2, .pop1, .pop2, .tl1, .tl2, .tloop, .loc1, .loc2, .pl1, .pl2,
    .ploop, .pu1, .pu2, .done}
  complete := by intro x; cases x <;> simp

/-- **The rule machine's program is the schema, wired.** Each field's continuation is the next
field's entry; a list's element continues back to that list's loop. -/
def ruleProgram : RLbl → TM2.Stmt alph RLbl St
  | .src1 => pairFirst .src2
  | .src2 => numSecond .src1 .pop1
  | .pop1 => pairFirst .pop2
  | .pop2 => numSecond .pop1 .tl1
  | .tl1 => pairFirst .tl2
  | .tl2 => numSecondCtr .c0 .tl1 .tloop
  | .tloop => loopCtr .c0 .loc1 .done
  | .loc1 => pairFirst .loc2
  | .loc2 => numSecond .loc1 .pl1
  | .pl1 => pairFirst .pl2
  | .pl2 => numSecondCtr .c1 .pl1 .ploop
  | .ploop => loopCtr .c1 .pu1 .tloop
  | .pu1 => pairFirst .pu2
  | .pu2 => numSecond .pu1 .ploop
  | .done => finishStmt

/-- **The rule reader, as a bundled machine.** Its input alphabet is `Bool`, so
`Turing.initList` starts it directly. -/
def ruleReader : FinTM2 where
  K := Stk
  k₀ := .inp
  k₁ := .out
  Γ := alph
  Λ := RLbl
  main := .src1
  σ := St
  initialState := .start
  m := ruleProgram

/-! ## The rule production, as field data -/

/-- A target's location. -/
def fLoc : Field RLbl Nat := unaryF .loc1 .pl1

/-- An element of a target's push list. -/
def fPu : Field RLbl Nat := unaryF .pu1 .ploop

/-- A target's push list, on counter `c1`. -/
def fPush : Field RLbl (List Nat) := listF fPu .c1 .pl1 .tloop

/-- A target: a location and a push list. -/
def fTarget : Field RLbl (Nat × List Nat) := prodF fLoc fPush

/-- **A counted list over a composed element**: the rule's target list, on counter `c0`. -/
def fTargets : Field RLbl (List (Nat × List Nat)) := listF fTarget .c0 .tl1 .done

/-- The rule's source. -/
def fSrc : Field RLbl Nat := unaryF .src1 .pop1

/-- The rule's popped symbol. -/
def fPop : Field RLbl Nat := unaryF .pop1 .tl1

/-- **The rule production, compiled from its shape.** -/
def fRule : Field RLbl (Nat × (Nat × List (Nat × List Nat))) :=
  prodF fSrc (prodF fPop fTargets)

/-! ## The state production

`encState` is the schema's tagged branch, with both branches a unary number. -/

/-- A state, on bits: a tag and a number. -/
def specState : List Bool → Option ((Nat ⊕ Nat) × List Bool) := tagSpec specNum specNum

/-- The encoder of a state. -/
def encStateB : (Nat ⊕ Nat) → List Bool := encTag encNum encNum

/-- The cost of a state. -/
def costStateB : (Nat ⊕ Nat) → Nat := costTag costNum costNum

/-- **The language of the state machine**: complete encodings of a tagged state. -/
def stateLang : List Bool → Bool := completeOf specState

/-- The state machine's labels. -/
inductive SLbl where
  /-- The tag pair, first bit. -/
  | t1
  /-- The tag pair, second bit. -/
  | t2
  /-- The number, first bit. -/
  | n1
  /-- The number, second bit. -/
  | n2
  /-- The finish. -/
  | done
  deriving DecidableEq, Repr

instance : Fintype SLbl where
  elems := {.t1, .t2, .n1, .n2, .done}
  complete := by intro x; cases x <;> simp

/-- The number both tag branches share. -/
def fNum : Field SLbl Nat := unaryF .n1 .done

/-- **The tagged state production, compiled from its shape.** -/
def fState : Field SLbl (Nat ⊕ Nat) := tagF fNum fNum .t1

/-- The state machine: a tag pair, then the number both branches share. -/
def stateProgram : SLbl → TM2.Stmt alph SLbl St
  | .t1 => pairFirst .t2
  | .t2 => tagSecond .n1 .n1
  | .n1 => pairFirst .n2
  | .n2 => numSecond .n1 .done
  | .done => finishStmt

/-- **The state reader, as a bundled machine.** -/
def stateReader : FinTM2 where
  K := Stk
  k₀ := .inp
  k₁ := .out
  Γ := alph
  Λ := SLbl
  main := .t1
  σ := St
  initialState := .start
  m := stateProgram

/-! ## The whole query grammar

`Encode.encQuery` is seven fields and then the end of input:

```
query = list state × list unary × list rule × list edge × list state × state × list unary
rule  = unary × unary × list target        target = unary × list unary
edge  = state × unary × list state         state  = tag unary unary
```

Every one is an instance of the four shapes. The labels are indexed by **site**: a number
field has two, a tag pair two, a list three, and there is one finish — sixty-two in all — and
the wiring is four small functions, so the program itself is seven clauses. The three counters
carry the three nesting depths: the query's own lists on `c0`, a rule's target list and an
edge's state list on `c1`, a target's push list on `c2`. -/

/-- **The sweeps of a validator's clause**: one repeated check each, with its own copy of the
traversal and its own scan. -/
inductive Sweep where
  /-- The rules' sources. -/
  | s1
  /-- The rules' popped symbols. -/
  | s2
  /-- The rules' targets' control locations. -/
  | s3
  /-- The edges' sources. -/
  | s4
  /-- The edges' letters. -/
  | s5
  /-- The edges' obligations. -/
  | s6
  /-- The obligation lists' canonicality: the declared states, walked per edge. -/
  | s7
  /-- Its **compare** traversal — a second site copy the same pass uses. -/
  | s8
  /-- Deduplication: the declared state a pair's obligation test is at. -/
  | s9
  /-- Deduplication: the first edge's obligations. -/
  | s10
  /-- Deduplication: the second edge's obligations, when the first has that state. -/
  | s11
  /-- Deduplication: the second edge's obligations, when the first does not. -/
  | s12
  /-- Deduplication: the first edge's source. -/
  | s13
  /-- Deduplication: the second edge's source. -/
  | s14
  /-- Deduplication: the first edge's letter. -/
  | s15
  /-- Deduplication: the second edge's letter. -/
  | s16
  /-- The final states' scope. -/
  | s17
  /-- The queried state's tag and scope. -/
  | s18
  deriving DecidableEq, Repr

instance : Fintype Sweep where
  elems := {.s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11, .s12, .s13, .s14,
    .s15, .s16, .s17, .s18}
  complete := by intro x; cases x <;> simp

/-- The lists a sweep's traversal re-reads. -/
inductive RLst where
  /-- The declared states. -/
  | states
  /-- The declared letters. -/
  | letters
  /-- The system's rules. -/
  | rules
  /-- A rule's targets. -/
  | targets
  /-- A target's push word. -/
  | push
  /-- The declared states again, as a **table scan's prelude**: read to reach the alphabet. -/
  | pstates
  /-- The automaton's edges. -/
  | edges
  /-- An edge's obligation states. -/
  | etargets
  /-- The declared states **dispatched one at a time**: the subject of a lockstep walk. -/
  | dstates
  /-- The obligation list of the **one** edge a round is checking. -/
  | qetargets
  /-- The automaton's final states. -/
  | final
  deriving DecidableEq, Repr

instance : Fintype RLst where
  elems := {.states, .letters, .rules, .targets, .push, .pstates, .edges, .etargets, .dstates,
    .qetargets, .final}
  complete := by intro x; cases x <;> simp

/-- The number fields a sweep's traversal reads. -/
inductive RNum where
  /-- The number inside a declared state. -/
  | sn
  /-- A declared letter. -/
  | le
  /-- A rule's source. -/
  | rs
  /-- A rule's popped symbol. -/
  | rp
  /-- A target's location. -/
  | lc
  /-- A symbol of a target's push word. -/
  | pu
  /-- The number inside a prelude state. -/
  | psn
  /-- The number inside an edge's source state. -/
  | en
  /-- An edge's letter. -/
  | ew
  /-- The number inside an edge's obligation state. -/
  | etn
  /-- The number inside a **dispatched** declared state. -/
  | dsn
  /-- The number inside the checked edge's source state. -/
  | qen
  /-- The checked edge's letter. -/
  | qew
  /-- The number inside an obligation of the checked edge. -/
  | qetn
  /-- The number inside a final state. -/
  | fn'
  /-- The number inside the queried state. -/
  | qn'
  deriving DecidableEq, Repr

instance : Fintype RNum where
  elems := {.sn, .le, .rs, .rp, .lc, .pu, .psn, .en, .ew, .etn, .dsn, .qen, .qew, .qetn,
    .fn', .qn'}
  complete := by intro x; cases x <;> simp

/-- The tagged branches a sweep's traversal reads. -/
inductive RTag where
  /-- A declared state. -/
  | st
  /-- A prelude state. -/
  | pst
  /-- An edge's source state. -/
  | es
  /-- An edge's obligation state. -/
  | ets
  /-- A **dispatched** declared state. -/
  | dst
  /-- The checked edge's source state. -/
  | qes
  /-- An obligation of the checked edge. -/
  | qets
  /-- A final state. -/
  | fs'
  /-- The queried state. -/
  | qs'
  deriving DecidableEq, Repr

instance : Fintype RTag where
  elems := {.st, .pst, .es, .ets, .dst, .qes, .qets, .fs', .qs'}
  complete := by intro x; cases x <;> simp

/-- The sites of the grammar's number fields. -/
inductive NumSite where
  /-- The number inside a declared state. -/
  | sn
  /-- A declared letter. -/
  | le
  /-- A rule's source. -/
  | rs
  /-- A rule's popped symbol. -/
  | rp
  /-- A target's location. -/
  | lc
  /-- A symbol of a target's push word. -/
  | pu
  /-- The number inside an edge's source state. -/
  | en
  /-- An edge's letter. -/
  | ew
  /-- The number inside an edge's obligation state. -/
  | etn
  /-- The number inside a final state. -/
  | fn
  /-- The number inside the queried state. -/
  | qn
  /-- A symbol of the queried stack. -/
  | ku
  /-- The number inside a declared state, on a **repeated check's** traversal. -/
  | rsn
  /-- A declared letter, on a repeated check's traversal. -/
  | rle
  /-- A rule's source, on a repeated check's traversal. -/
  | rrs
  /-- A rule's popped symbol, on a repeated check's traversal. -/
  | rrp
  /-- A target's location, on a repeated check's traversal. -/
  | rlc
  /-- A symbol of a target's push word, on a repeated check's traversal. -/
  | rpu
  /-- A number field of a **clause sweep's** traversal. -/
  | sn' (s : Sweep) (i : RNum)
  deriving DecidableEq, Repr

instance : Fintype NumSite where
  elems := {.sn, .le, .rs, .rp, .lc, .pu, .en, .ew, .etn, .fn, .qn, .ku, .rsn, .rle, .rrs,
      .rrp, .rlc, .rpu} ∪
    (Finset.univ.image fun p : Sweep × RNum => NumSite.sn' p.1 p.2)
  complete := by
    intro x
    cases x with
    | sn' s i =>
      simp only [Finset.mem_union, Finset.mem_image]
      exact Or.inr ⟨(s, i), by simp⟩
    | _ => simp

/-- The sites of the grammar's tagged branches. -/
inductive TagSite where
  /-- A declared state. -/
  | st
  /-- An edge's source state. -/
  | es
  /-- An edge's obligation state. -/
  | ets
  /-- A final state. -/
  | fs
  /-- The queried state. -/
  | qs
  /-- A declared state, on a **repeated check's** traversal. -/
  | rst
  /-- A tagged branch of a **clause sweep's** traversal. -/
  | st' (s : Sweep) (i : RTag)
  deriving DecidableEq, Repr

instance : Fintype TagSite where
  elems := {.st, .es, .ets, .fs, .qs, .rst} ∪
    (Finset.univ.image fun p : Sweep × RTag => TagSite.st' p.1 p.2)
  complete := by
    intro x
    cases x with
    | st' s i =>
      simp only [Finset.mem_union, Finset.mem_image]
      exact Or.inr ⟨(s, i), by simp⟩
    | _ => simp

/-- The sites of the grammar's lists. -/
inductive ListSite where
  /-- The declared states. -/
  | states
  /-- The declared letters. -/
  | letters
  /-- The system's rules. -/
  | rules
  /-- A rule's targets. -/
  | targets
  /-- A target's push word. -/
  | push
  /-- The automaton's edges. -/
  | edges
  /-- An edge's obligation states. -/
  | etargets
  /-- The automaton's final states. -/
  | final
  /-- The queried stack. -/
  | stack
  /-- The declared states, on a **repeated check's** traversal. -/
  | rstates
  /-- The declared letters, on a repeated check's traversal. -/
  | rletters
  /-- The system's rules, on a repeated check's traversal. -/
  | rrules
  /-- A rule's targets, on a repeated check's traversal. -/
  | rtargets
  /-- A target's push word, on a repeated check's traversal. -/
  | rpush
  /-- A list of a **clause sweep's** traversal. -/
  | ls' (s : Sweep) (i : RLst)
  deriving DecidableEq, Repr

instance : Fintype ListSite where
  elems := {.states, .letters, .rules, .targets, .push, .edges, .etargets, .final, .stack,
      .rstates, .rletters, .rrules, .rtargets, .rpush} ∪
    (Finset.univ.image fun p : Sweep × RLst => ListSite.ls' p.1 p.2)
  complete := by
    intro x
    cases x with
    | ls' s i =>
      simp only [Finset.mem_union, Finset.mem_image]
      exact Or.inr ⟨(s, i), by simp⟩
    | _ => simp

/-- A pair-reading field's two labels. -/
inductive NPos where
  /-- The first bit of a pair. -/
  | p1
  /-- The second bit of a pair. -/
  | p2
  deriving DecidableEq, Repr

instance : Fintype NPos where
  elems := {.p1, .p2}
  complete := by intro x; cases x <;> simp

/-- A list's three labels. -/
inductive LPos where
  /-- The length prefix's first bit. -/
  | l1
  /-- The length prefix's second bit. -/
  | l2
  /-- The counted loop. -/
  | loop
  deriving DecidableEq, Repr

instance : Fintype LPos where
  elems := {.l1, .l2, .loop}
  complete := by intro x; cases x <;> simp

/-- The labels a **validating traversal** reserves: a second pass over the declared states,
the comparison pipeline of [the work stacks](../Work/Defs.lean), and the verdict.
`queryProgram` halts at all of them; an instrumented machine uses them. -/
inductive VPos where
  /-- Restore the echoed input for the second pass. -/
  | rst
  /-- The second pass's length prefix, first bit. -/
  | sl1
  /-- The second pass's length prefix, second bit. -/
  | sl2
  /-- The second pass's loop. -/
  | sloop
  /-- An item's tag pair, first bit. -/
  | it1
  /-- An item's tag pair, second bit. -/
  | it2
  /-- An item's number, first bit. -/
  | in1
  /-- An item's number, second bit. -/
  | in2
  /-- Duplicate the key. -/
  | dupK
  /-- Duplicate the key's tag. -/
  | dupKT
  /-- Restore the key. -/
  | rstK
  /-- Restore the key's tag. -/
  | rstKT
  /-- Compare the indices. -/
  | eqI
  /-- Compare the tags. -/
  | eqT
  /-- Record a match. -/
  | setF
  /-- Clear the item's index. -/
  | clrI
  /-- Clear the key's copy. -/
  | clrA
  /-- Clear the item's tag. -/
  | clrIT
  /-- Clear the key's tag copy. -/
  | clrAT
  /-- Discard whatever input is left. -/
  | fin
  /-- The verdict. -/
  | verdict
  /-- A repeated check's dispatcher: skip this item, or check it. -/
  | dsp
  /-- The checked item's key, first bit. -/
  | kn1
  /-- The checked item's key, second bit. -/
  | kn2
  /-- Drop the subject list's remaining count. -/
  | clr0
  /-- Park what is left of the input. -/
  | park
  /-- Restore the encoding for the table scan. -/
  | rst2
  /-- The table's length prefix, first bit. -/
  | tl1
  /-- The table's length prefix, second bit. -/
  | tl2
  /-- The table scan's loop. -/
  | tloop
  /-- A table item's tag pair, first bit. -/
  | ti1
  /-- A table item's tag pair, second bit. -/
  | ti2
  /-- A table item's number, first bit. -/
  | tn1
  /-- A table item's number, second bit. -/
  | tn2
  /-- Duplicate the key, on the table scan. -/
  | tdupK
  /-- Duplicate the key's tag, on the table scan. -/
  | tdupKT
  /-- Restore the key, on the table scan. -/
  | trstK
  /-- Restore the key's tag, on the table scan. -/
  | trstKT
  /-- Compare the indices, on the table scan. -/
  | teqI
  /-- Compare the tags, on the table scan. -/
  | teqT
  /-- Record a match, on the table scan. -/
  | tsetF
  /-- Clear the item's index, on the table scan. -/
  | tclrI
  /-- Clear the key's copy, on the table scan. -/
  | tclrA
  /-- Clear the item's tag, on the table scan. -/
  | tclrIT
  /-- Clear the key's tag copy, on the table scan. -/
  | tclrAT
  /-- Park what the table scan left unread. -/
  | tfin
  /-- A round's verdict: a key that is not in the table rejects. -/
  | rvd
  /-- Clear the flag between rounds. -/
  | clrF
  /-- Clear the key between rounds. -/
  | clrK
  /-- Advance the round index. -/
  | inc
  /-- Restore the encoding for the next round. -/
  | rstA
  /-- Copy the round index onto the skip counter. -/
  | dupI
  /-- Put the round index back. -/
  | cpI
  /-- Every item has been checked. -/
  | exh
  /-- Accept. -/
  | acc
  deriving DecidableEq, Repr

set_option maxRecDepth 8000 in
instance : Fintype VPos where
  elems := {.rst, .sl1, .sl2, .sloop, .it1, .it2, .in1, .in2, .dupK, .dupKT, .rstK, .rstKT, .eqI,
    .eqT, .setF, .clrI, .clrA, .clrIT, .clrAT, .fin, .verdict, .dsp, .kn1, .kn2, .clr0, .park,
    .rst2, .tl1, .tl2, .tloop, .ti1, .ti2, .tn1, .tn2, .tdupK, .tdupKT, .trstK, .trstKT,
    .teqI, .teqT, .tsetF, .tclrI, .tclrA, .tclrIT, .tclrAT, .tfin, .rvd, .clrF, .clrK, .inc,
    .rstA, .dupI, .cpI, .exh, .acc}
  complete := by intro x; cases x <;> decide

/-- The labels a **clause sweep** reserves: its traversal's dispatchers and tees, its table
scan, its verdict, and the handover to the next pass. `queryProgram` halts at all of them. -/
inductive SPos where
  /-- The subject list's dispatcher: skip this item, or check it. -/
  | dsp
  /-- The checked item's key, first bit. -/
  | kn1
  /-- The checked item's key, second bit. -/
  | kn2
  /-- The checked item's key's **tag** pair, first bit. -/
  | kt1
  /-- The checked item's key's tag pair, second bit. -/
  | kt2
  /-- An inner item's key's tag pair, first bit. -/
  | tkt1
  /-- An inner item's key's tag pair, second bit. -/
  | tkt2
  /-- The round's **tag** verdict: the key must carry the `r` tag. -/
  | rvdT
  /-- Clear the key's tag. -/
  | clrKT
  /-- A second number field of the checked item, first bit. -/
  | pn1
  /-- A second number field of the checked item, second bit. -/
  | pn2
  /-- Drop the subject list's remaining count. -/
  | clr0
  /-- Drop an inner list's remaining count. -/
  | clr1
  /-- An inner list's dispatcher. -/
  | tdsp
  /-- An inner item's key, first bit. -/
  | tkn1
  /-- An inner item's key, second bit. -/
  | tkn2
  /-- Park what is left of the input. -/
  | park
  /-- Restore the encoding for the table scan. -/
  | rst2
  /-- The table's length prefix, first bit. -/
  | tl1
  /-- The table's length prefix, second bit. -/
  | tl2
  /-- The table scan's loop. -/
  | tloop
  /-- A table item's tag pair, first bit. -/
  | ti1
  /-- A table item's tag pair, second bit. -/
  | ti2
  /-- A table item's number, first bit. -/
  | tn1
  /-- A table item's number, second bit. -/
  | tn2
  /-- Duplicate the key. -/
  | tdupK
  /-- Duplicate the key's tag. -/
  | tdupKT
  /-- Restore the key. -/
  | trstK
  /-- Restore the key's tag. -/
  | trstKT
  /-- Compare the indices. -/
  | teqI
  /-- Compare the tags. -/
  | teqT
  /-- Record a match. -/
  | tsetF
  /-- Clear the item's index. -/
  | tclrI
  /-- Clear the key's copy. -/
  | tclrA
  /-- Clear the item's tag. -/
  | tclrIT
  /-- Clear the key's tag copy. -/
  | tclrAT
  /-- Park what the table scan left unread. -/
  | tfin
  /-- The round's verdict. -/
  | rvd
  /-- Clear the flag. -/
  | clrF
  /-- Clear the key. -/
  | clrK
  /-- Advance the round index. -/
  | inc
  /-- Restore the encoding for the next round. -/
  | rstA
  /-- Copy the round index onto the skip countdown. -/
  | dupI
  /-- Put the round index back. -/
  | cpI
  /-- Nothing left to check. -/
  | exh
  /-- Clear the round index. -/
  | xclr
  /-- Restore the encoding for the next pass. -/
  | xrst
  /-- Restore the encoding for the **first** pass. -/
  | erst
  /-- The **lockstep walk's** dispatcher over the declared states. -/
  | sdsp
  /-- The declared states are exhausted: the cursor must be, too. -/
  | efin
  /-- The edges list's dispatcher: skip this edge, or this is the one being checked. -/
  | edsp
  /-- After the checked edge's letter: its obligation list is the table, or the cursor's list. -/
  | qc0
  /-- Put the cursor back. -/
  | cpM
  /-- The membership verdict's hit path. -/
  | hit
  /-- One tick stands for a hit. -/
  | hit2
  /-- The membership verdict's miss path. -/
  | miss
  /-- Restore the encoding for the compare traversal. -/
  | crst
  /-- Copy the edge index onto the skip countdown. -/
  | cdup
  /-- Put the edge index back. -/
  | ccp
  /-- The obligation at the cursor: compare it against the key. -/
  | qtee
  /-- Reject. -/
  | qrej
  /-- One table item: the obligation at the cursor. -/
  | qcz
  /-- The checked edge's obligations are exhausted. -/
  | qex
  /-- The cursor must be exactly the obligation count. -/
  | qend
  /-- This edge's walk is done. -/
  | eok
  /-- More edges to check. -/
  | more
  /-- Clear the cursor. -/
  | mclr
  /-- Clear the state index. -/
  | jclr
  /-- Advance the edge index. -/
  | iup
  /-- Advance the state index. -/
  | jup
  /-- Advance the cursor. -/
  | mup
  /-- Park what is left of the input between edges. -/
  | apark
  /-- Every edge has been checked. -/
  | qdone
  /-- Clear the key at the handover. -/
  | xclrK
  /-- Clear the key's tag at the handover. -/
  | xclrT
  /-- Clear the state index at the handover. -/
  | xclr2
  /-- Clear the cursor at the handover. -/
  | xclr3
  /-- Deduplication: the second edge index starts one past the first. -/
  | kini
  /-- Deduplication: this test found the two edges **alike**, so the next test runs. -/
  | agr
  /-- Deduplication: this test told them **apart**, so the pair is done. -/
  | dif
  /-- The pair is done: clear the flag. -/
  | padv
  /-- The pair is done: clear the key. -/
  | pclrK
  /-- The pair is done: clear the key's tag. -/
  | pclrT
  /-- The pair is done: clear the state index. -/
  | pclrJ
  /-- The pair is done: advance the second edge index. -/
  | pup
  /-- The pair is done: restore the encoding. -/
  | prst
  /-- The second edge index ran past the edges: park what is left. -/
  | nxi
  /-- Clear the key, between first edges. -/
  | nclrK
  /-- Clear the key's tag, between first edges. -/
  | nclrT
  /-- Clear the state index, between first edges. -/
  | nclrJ
  /-- Clear the flag, between first edges. -/
  | nclrF
  /-- Clear the skip countdown, between first edges. -/
  | nclrS
  /-- Clear the second edge index, between first edges. -/
  | nclrX
  /-- Advance the first edge index. -/
  | niup
  /-- Copy the first edge index onto the second. -/
  | ndup
  /-- Put the first edge index back. -/
  | ncp
  /-- The second edge index starts one past it. -/
  | nkup
  /-- Restore the encoding for the next pair. -/
  | nrst
  /-- Every pair has been checked: park what is left. -/
  | hpark
  /-- Clear the skip countdown at the handover. -/
  | hclrS
  /-- Clear the state index at the handover. -/
  | hclrJ
  /-- Clear the second edge index at the handover. -/
  | hclrX
  /-- Clear the first edge index at the handover. -/
  | hclrI
  /-- Restore the encoding at the handover. -/
  | hrst
  /-- Accept. -/
  | acc
  deriving DecidableEq, Repr

set_option maxRecDepth 8000 in
instance : Fintype SPos where
  elems := {.dsp, .kn1, .kn2, .kt1, .kt2, .tkt1, .tkt2, .rvdT, .clrKT, .pn1, .pn2, .clr0,
    .clr1, .tdsp, .tkn1, .tkn2, .park, .rst2, .tl1, .tl2, .tloop, .ti1, .ti2, .tn1, .tn2,
    .tdupK, .tdupKT, .trstK, .trstKT, .teqI, .teqT, .tsetF, .tclrI, .tclrA, .tclrIT, .tclrAT,
    .tfin, .rvd, .clrF, .clrK, .inc, .rstA, .dupI, .cpI, .exh, .xclr, .xrst, .erst, .sdsp,
    .efin, .edsp, .qc0, .cpM, .hit, .hit2, .miss, .crst, .cdup, .ccp, .qtee, .qrej, .qcz, .qex,
    .qend, .eok, .more, .mclr, .jclr, .iup, .jup, .mup, .apark, .qdone, .xclrK, .xclrT, .xclr2,
    .xclr3, .kini, .agr, .dif, .padv, .pclrK, .pclrT, .pclrJ, .pup, .prst, .nxi, .nclrK,
    .nclrT, .nclrJ, .nclrF, .nclrS, .nclrX, .niup, .ndup, .ncp, .nkup, .nrst, .hpark, .hclrS,
    .hclrJ, .hclrX, .hclrI, .hrst, .acc}
  complete := by intro x; cases x <;> decide

/-- The query machine's labels, indexed by site. -/
inductive QLbl where
  /-- A number field's label. -/
  | num (i : NumSite) (p : NPos)
  /-- A tag pair's label. -/
  | tag (i : TagSite) (p : NPos)
  /-- A list's label. -/
  | lst (i : ListSite) (p : LPos)
  /-- The finish. -/
  | done
  /-- A label reserved for a validating traversal. -/
  | val (v : VPos)
  /-- A label reserved for a clause sweep. -/
  | sw (s : Sweep) (v : SPos)
  deriving DecidableEq, Repr

instance : Fintype QLbl where
  elems :=
    (Finset.univ.image fun p : NumSite × NPos => QLbl.num p.1 p.2) ∪
      (Finset.univ.image fun p : TagSite × NPos => QLbl.tag p.1 p.2) ∪
        (Finset.univ.image fun p : ListSite × LPos => QLbl.lst p.1 p.2) ∪
          (Finset.univ.image QLbl.val) ∪
            (Finset.univ.image fun p : Sweep × SPos => QLbl.sw p.1 p.2) ∪ {QLbl.done}
  complete := by
    intro x
    cases x with
    | num i p =>
      simp only [Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨(i, p), by simp⟩))))
    | tag i p =>
      simp only [Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(i, p), by simp⟩))))
    | lst i p =>
      simp only [Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(i, p), by simp⟩)))
    | done => simp
    | val v =>
      simp only [Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl (Or.inr ⟨v, by simp⟩))
    | sw s v =>
      simp only [Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inr ⟨(s, v), by simp⟩)

/-! ### The wiring

Four functions say where each field continues, which field a tag enters, and which counter,
element and continuation each list has. This **is** the grammar. -/

/-- Where each number field continues. -/
def numCont : NumSite → QLbl
  | .sn => .lst .states .loop
  | .le => .lst .letters .loop
  | .rs => .num .rp .p1
  | .rp => .lst .targets .l1
  | .lc => .lst .push .l1
  | .pu => .lst .push .loop
  | .en => .num .ew .p1
  | .ew => .lst .etargets .l1
  | .etn => .lst .etargets .loop
  | .fn => .lst .final .loop
  | .qn => .lst .stack .l1
  | .ku => .lst .stack .loop
  | .rsn => .lst .rstates .loop
  | .rle => .lst .rletters .loop
  | .rrs => .num .rrp .p1
  | .rrp => .lst .rtargets .l1
  | .rlc => .lst .rpush .l1
  | .rpu => .lst .rpush .loop
  | .sn' s .sn => .lst (.ls' s .states) .loop
  | .sn' s .le => .lst (.ls' s .letters) .loop
  | .sn' s .rs => .num (.sn' s .rp) .p1
  | .sn' s .rp => .lst (.ls' s .targets) .l1
  | .sn' s .lc => .lst (.ls' s .push) .l1
  | .sn' s .pu => .lst (.ls' s .push) .loop
  | .sn' s .psn => .lst (.ls' s .pstates) .loop
  | .sn' s .en => .num (.sn' s .ew) .p1
  | .sn' s .ew => .lst (.ls' s .etargets) .l1
  | .sn' s .etn => .lst (.ls' s .etargets) .loop
  | .sn' s .dsn => .lst (.ls' s .dstates) .loop
  | .sn' .s15 .qen => .sw .s15 .pn1
  | .sn' .s16 .qen => .sw .s16 .qc0
  | .sn' s .qen => .num (.sn' s .qew) .p1
  | .sn' s .qew => .sw s .qc0
  | .sn' s .qetn => .lst (.ls' s .qetargets) .loop
  | .sn' s .fn' => .lst (.ls' s .final) .loop
  | .sn' s .qn' => .sw s .exh

/-- The number field a tagged branch enters — the same for both tags, since both branches of
`Encode.encState` are a unary number. -/
def tagBranch : TagSite → QLbl
  | .st => .num .sn .p1
  | .es => .num .en .p1
  | .ets => .num .etn .p1
  | .fs => .num .fn .p1
  | .qs => .num .qn .p1
  | .rst => .num .rsn .p1
  | .st' s .st => .num (.sn' s .sn) .p1
  | .st' s .pst => .num (.sn' s .psn) .p1
  | .st' s .es => .num (.sn' s .en) .p1
  | .st' s .ets => .num (.sn' s .etn) .p1
  | .st' s .dst => .num (.sn' s .dsn) .p1
  | .st' s .qes => .num (.sn' s .qen) .p1
  | .st' s .qets => .num (.sn' s .qetn) .p1
  | .st' s .fs' => .num (.sn' s .fn') .p1
  | .st' s .qs' => .num (.sn' s .qn') .p1

/-- Each list's counter: the query's own lists at depth zero, a rule's targets and an edge's
obligations at depth one, a target's push word at depth two. -/
def lstCtr : ListSite → Ctr
  | .states => .c0
  | .letters => .c0
  | .rules => .c0
  | .edges => .c0
  | .final => .c0
  | .stack => .c0
  | .targets => .c1
  | .etargets => .c1
  | .push => .c2
  | .rstates => .c0
  | .rletters => .c0
  | .rrules => .c0
  | .rtargets => .c1
  | .rpush => .c2
  | .ls' _ .states => .c0
  | .ls' _ .letters => .c0
  | .ls' _ .rules => .c0
  | .ls' _ .pstates => .c0
  | .ls' _ .edges => .c0
  | .ls' _ .dstates => .c0
  | .ls' _ .final => .c0
  | .ls' _ .targets => .c1
  | .ls' _ .qetargets => .c1
  | .ls' _ .etargets => .c1
  | .ls' _ .push => .c2

/-- Each list's element field. -/
def lstElem : ListSite → QLbl
  | .states => .tag .st .p1
  | .letters => .num .le .p1
  | .rules => .num .rs .p1
  | .targets => .num .lc .p1
  | .push => .num .pu .p1
  | .edges => .tag .es .p1
  | .etargets => .tag .ets .p1
  | .final => .tag .fs .p1
  | .stack => .num .ku .p1
  | .rstates => .tag .rst .p1
  | .rletters => .num .rle .p1
  | .rrules => .val .dsp
  | .rtargets => .num .rlc .p1
  | .rpush => .num .rpu .p1
  | .ls' s .states => .tag (.st' s .st) .p1
  | .ls' s .letters => .num (.sn' s .le) .p1
  | .ls' .s1 .rules => .sw .s1 .dsp
  | .ls' .s2 .rules => .sw .s2 .dsp
  | .ls' s .rules => .num (.sn' s .rs) .p1
  | .ls' .s3 .targets => .sw .s3 .tdsp
  | .ls' s .targets => .num (.sn' s .lc) .p1
  | .ls' s .push => .num (.sn' s .pu) .p1
  | .ls' s .pstates => .tag (.st' s .pst) .p1
  | .ls' .s4 .edges => .sw .s4 .dsp
  | .ls' .s5 .edges => .sw .s5 .dsp
  | .ls' .s7 .edges => .sw .s7 .edsp
  | .ls' .s8 .edges => .sw .s8 .edsp
  | .ls' .s10 .edges => .sw .s10 .edsp
  | .ls' .s11 .edges => .sw .s11 .edsp
  | .ls' .s12 .edges => .sw .s12 .edsp
  | .ls' .s13 .edges => .sw .s13 .edsp
  | .ls' .s14 .edges => .sw .s14 .edsp
  | .ls' .s15 .edges => .sw .s15 .edsp
  | .ls' .s16 .edges => .sw .s16 .edsp
  | .ls' s .edges => .tag (.st' s .es) .p1
  | .ls' .s6 .etargets => .sw .s6 .tdsp
  | .ls' s .etargets => .tag (.st' s .ets) .p1
  | .ls' s .dstates => .sw s .sdsp
  | .ls' s .qetargets => .sw s .tdsp
  | .ls' .s17 .final => .sw .s17 .dsp
  | .ls' s .final => .tag (.st' s .fs') .p1

/-- Each list's continuation: the next field of the query, or the enclosing loop. -/
def lstCont : ListSite → QLbl
  | .states => .lst .letters .l1
  | .letters => .lst .rules .l1
  | .rules => .lst .edges .l1
  | .edges => .lst .final .l1
  | .final => .tag .qs .p1
  | .stack => .done
  | .targets => .lst .rules .loop
  | .push => .lst .targets .loop
  | .etargets => .lst .edges .loop
  | .rstates => .lst .rletters .l1
  | .rletters => .lst .rrules .l1
  | .rrules => .val .exh
  | .rtargets => .lst .rrules .loop
  | .rpush => .lst .rtargets .loop
  | .ls' s .states => .lst (.ls' s .letters) .l1
  | .ls' s .letters => .lst (.ls' s .rules) .l1
  | .ls' .s1 .rules => .sw .s1 .exh
  | .ls' .s2 .rules => .sw .s2 .exh
  | .ls' .s3 .rules => .sw .s3 .exh
  | .ls' s .rules => .lst (.ls' s .edges) .l1
  | .ls' .s17 .edges => .lst (.ls' .s17 .final) .l1
  | .ls' .s18 .edges => .lst (.ls' .s18 .final) .l1
  | .ls' s .edges => .sw s .exh
  | .ls' s .targets => .lst (.ls' s .rules) .loop
  | .ls' s .etargets => .lst (.ls' s .edges) .loop
  | .ls' s .push => .lst (.ls' s .targets) .loop
  | .ls' s .pstates => .sw s .tl1
  | .ls' s .dstates => .sw s .efin
  | .ls' s .qetargets => .sw s .qex
  | .ls' .s17 .final => .sw .s17 .exh
  | .ls' s .final => .sw s .dsp

/-- **The query machine's program**: seven clauses, because the wiring is data. -/
def queryProgram : QLbl → TM2.Stmt alph QLbl St
  | .num i .p1 => pairFirst (.num i .p2)
  | .num i .p2 => numSecond (.num i .p1) (numCont i)
  | .tag i .p1 => pairFirst (.tag i .p2)
  | .tag i .p2 => tagSecond (tagBranch i) (tagBranch i)
  | .lst i .l1 => pairFirst (.lst i .l2)
  | .lst i .l2 => numSecondCtr (lstCtr i) (.lst i .l1) (.lst i .loop)
  | .lst i .loop => loopCtr (lstCtr i) (lstElem i) (lstCont i)
  | .done => finishStmt
  | .val _ => TM2.Stmt.halt
  | .sw _ _ => TM2.Stmt.halt

/-- The labels a validating traversal controls: the finish, and the labels reserved for a
validator's own stages. `queryProgram` halts at all of them. -/
def ctrlLbl : QLbl → Bool
  | .done => true
  | .val _ => true
  | .sw _ _ => true
  | _ => false

/-- **A machine reads the query** when it agrees with `queryProgram` at every label of the
grammar — it may do anything at the finish and at the reserved labels. This is the hook a
validation stage uses: it inherits the whole decoder, including the traversal the repeated
checks re-run, and only supplies what happens at its own labels. -/
def ReadsQuery (M : QLbl → TM2.Stmt alph QLbl St) : Prop :=
  ∀ l, ctrlLbl l = false → M l = queryProgram l

/-- **The query reader, as a bundled machine.** Its input alphabet is `Bool`, so
`Turing.initList` starts it directly. -/
def queryReader : FinTM2 where
  K := Stk
  k₀ := .inp
  k₁ := .out
  Γ := alph
  Λ := QLbl
  main := .lst .states .l1
  σ := St
  initialState := .start
  m := queryProgram

/-! ### The compiled fields -/

/-- A number field at a site. -/
def fNumAt (i : NumSite) : Field QLbl Nat := unaryF (.num i .p1) (numCont i)

/-- A tagged state at a site, both branches the same number field. -/
def fStateAt (tg : TagSite) (i : NumSite) : Field QLbl (Nat ⊕ Nat) :=
  tagF (fNumAt i) (fNumAt i) (.tag tg .p1)

/-- A list at a site, over a compiled element. -/
def fListAt {α : Type} (i : ListSite) (E : Field QLbl α) : Field QLbl (List α) :=
  listF E (lstCtr i) (.lst i .l1) (lstCont i)

/-- What a target reads: a location and a push word. -/
abbrev TargetTuple := Nat × List Nat

/-- What a rule reads: a source, a popped symbol, and targets. -/
abbrev RuleTuple := Nat × (Nat × List TargetTuple)

/-- What an edge reads: a source state, a letter, and obligation states. -/
abbrev EdgeTuple := (Nat ⊕ Nat) × (Nat × List (Nat ⊕ Nat))

/-- What the whole query reads. -/
abbrev QueryTuple :=
  List (Nat ⊕ Nat) × (List Nat × (List RuleTuple × (List EdgeTuple ×
    (List (Nat ⊕ Nat) × ((Nat ⊕ Nat) × List Nat)))))

/-- The declared states. -/
def fQStates : Field QLbl (List (Nat ⊕ Nat)) := fListAt .states (fStateAt .st .sn)

/-- The declared letters. -/
def fQLetters : Field QLbl (List Nat) := fListAt .letters (fNumAt .le)

/-- A target. -/
def fQTarget : Field QLbl TargetTuple := prodF (fNumAt .lc) (fListAt .push (fNumAt .pu))

/-- A rule's targets, on counter `c1`. -/
def fQTargets : Field QLbl (List TargetTuple) := fListAt .targets fQTarget

/-- A rule. -/
def fQRule : Field QLbl RuleTuple := prodF (fNumAt .rs) (prodF (fNumAt .rp) fQTargets)

/-- The system's rules, on counter `c0`. -/
def fQRules : Field QLbl (List RuleTuple) := fListAt .rules fQRule

/-- An edge's obligation states, on counter `c1`. -/
def fQEdgeTargets : Field QLbl (List (Nat ⊕ Nat)) := fListAt .etargets (fStateAt .ets .etn)

/-- An edge. -/
def fQEdge : Field QLbl EdgeTuple :=
  prodF (fStateAt .es .en) (prodF (fNumAt .ew) fQEdgeTargets)

/-- The automaton's edges. -/
def fQEdges : Field QLbl (List EdgeTuple) := fListAt .edges fQEdge

/-- The automaton's final states. -/
def fQFinal : Field QLbl (List (Nat ⊕ Nat)) := fListAt .final (fStateAt .fs .fn)

/-- The queried state. -/
def fQState : Field QLbl (Nat ⊕ Nat) := fStateAt .qs .qn

/-- The queried stack. -/
def fQStack : Field QLbl (List Nat) := fListAt .stack (fNumAt .ku)

/-- **The whole query production, compiled from its shape.** -/
def fQuery : Field QLbl QueryTuple :=
  prodF fQStates (prodF fQLetters (prodF fQRules (prodF fQEdges
    (prodF fQFinal (prodF fQState fQStack)))))

/-- The query specification on bits. -/
def specQuery : List Bool → Option (QueryTuple × List Bool) := fQuery.spec

/-- The query encoder on bits. -/
def encQueryB : QueryTuple → List Bool := fQuery.enc

/-- The exact transitions a query's fields cost. -/
def costQueryB : QueryTuple → Nat := fQuery.cost

/-- **The language of the query machine**: the bit strings that are a complete encoding of a
query, with nothing left over. -/
def queryLang : List Bool → Bool := langOf fQuery

/-! ### From tuples to the query structure

The machine reads tuples; `Encode.decQuery` returns a `Query`. These are the translations,
and `Thms.specQuery_decQuery` proves they agree. -/

/-- The target a tuple denotes. -/
def toTarget (t : TargetTuple) : Target Nat Nat := ⟨t.1, t.2⟩

/-- The rule a tuple denotes. -/
def toRule (r : RuleTuple) : Rule Nat Nat := ⟨r.1, r.2.1, r.2.2.map toTarget⟩

/-- The edge a tuple denotes. -/
def toEdge (e : EdgeTuple) : Saturation.Edge (Nat ⊕ Nat) Nat := ⟨e.1, e.2.1, e.2.2⟩

/-- The query a tuple denotes. -/
def toQuery (t : QueryTuple) : Query where
  states := t.1
  letters := t.2.1
  rules := t.2.2.1.map toRule
  edges := t.2.2.2.1.map toEdge
  final := t.2.2.2.2.1
  queryState := t.2.2.2.2.2.1
  stack := t.2.2.2.2.2.2

/-! ### The token-level product

`prodD` is the product of two token decoders — the shape `Encode.decQuery` is written out by
hand. `Thms.prodSpec_tokensBits` carries a compiled product onto it, and
`Thms.decQuery_parts` identifies `Encode.decQuery` with the seven-fold product plus the
end-of-input check. -/

/-- **A bit-level specification and a token-level decoder agree through the coding**: the same
value, the remainder re-encoded. This is the relation the shape combinators carry. -/
def Agree {α : Type} (S : List Bool → Option (α × List Bool))
    (D : List Tok → Option (α × List Tok)) : Prop :=
  ∀ ts, S (tokensBits ts) = (D ts).map fun p => (p.1, tokensBits p.2)

/-- The product of two token decoders. -/
def prodD {α β : Type} (A : List Tok → Option (α × List Tok))
    (B : List Tok → Option (β × List Tok)) : List Tok → Option ((α × β) × List Tok) :=
  fun ts =>
    match A ts with
    | none => none
    | some (a, ts') =>
        match B ts' with
        | none => none
        | some (b, ts'') => some ((a, b), ts'')

/-- A target, at the token level. -/
def decTargetD : List Tok → Option (TargetTuple × List Tok) :=
  prodD Encode.decNat (Encode.decListWith Encode.decNat)

/-- A rule, at the token level. -/
def decRuleD : List Tok → Option (RuleTuple × List Tok) :=
  prodD Encode.decNat (prodD Encode.decNat (Encode.decListWith decTargetD))

/-- An edge, at the token level. -/
def decEdgeD : List Tok → Option (EdgeTuple × List Tok) :=
  prodD Encode.decState (prodD Encode.decNat (Encode.decListWith Encode.decState))

/-- The seven fields of a query, at the token level, **without** the end-of-input check. -/
def decQueryD : List Tok → Option (QueryTuple × List Tok) :=
  prodD (Encode.decListWith Encode.decState)
    (prodD (Encode.decListWith Encode.decNat)
      (prodD (Encode.decListWith decRuleD)
        (prodD (Encode.decListWith decEdgeD)
          (prodD (Encode.decListWith Encode.decState)
            (prodD Encode.decState (Encode.decListWith Encode.decNat))))))

end Silmaril.Computability.Pds.Grammar
