module

public import Silmaril.Logic.Temporal.TLA.DataElab.IntegerSource.Defs
public import Silmaril.Logic.Smt.Uflia.Defs

/-! # A typed UFLIA encoding of lowered integer TLA+ obligations

This is an opt-in encoding of constant-level TLA+ obligations lowered in the pinned
`Naturals`/`Integers` profile (`DataElab.IntegerSource`) into ground, typed UFLIA. It is
separate from the untyped Boolean SMT encoding `TLA.Smt.encode`, which erases every atom.

**Profile.** Terms are `DataElab.Term IntegerSource.signature`. An external operator is
admitted only by its resolved declaration identity: `IntegerSource.operatorAt` must map it
to `.add`, `.sub`, `.lt`, `.le`, `.gt` or `.ge`, and the integer set to `.integers`. These are
the attested members of the pinned standard modules. A same-named operator from another
module, a local definition or any other primitive is refused. Display names are not read.

**Typing.** A rigid constant gets a sort only from a hypothesis of the exact form
`c \in Int` (with `Int` the pinned `Integers` member) or `c \in BOOLEAN`. These domain
hypotheses form the typing context. They stay premises of the source judgment, and they are
what the semantic transport uses. A constant without such a hypothesis, or used at the
other sort, is refused. Flexible variables are refused.

**Fragment.** Boolean: `TRUE`, `FALSE`, typed Boolean constants, `~`, `/\`, `\/`, `=>`,
`<=>`, integer `=` and `#`, and the four pinned comparisons. Integer: typed integer
constants, numerals, and the pinned `+` and binary `-`. Everything else is refused.

**Semantics.** The source judgment `Obligation.Valid policy` is the tagged-value
interpretation of `DataElab.Tagged` for one fixed `Policy`: every valuation that satisfies
the hypotheses satisfies the goal. Theorems hold for every policy, so no unspecified
arithmetic is used.

**Problem.** The UFLIA problem lists the encoded non-domain hypotheses and the negated
goal over the signature `signature`, whose symbols are the context positions: `Symbol.int i`
and `Symbol.bool i`.
-/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.Smt.Integer

open Resolution DataElab DataElab.Tagged Data.Tagged

universe u

abbrev Term := DataElab.Term IntegerSource.signature

/-! ## The UFLIA signature of a typing context -/

/-- The two admitted sorts of a constant. -/
inductive Kind where
  | int
  | bool
  deriving DecidableEq, Repr

/-- Constant `i` of the typing context, at its declared sort. -/
inductive Symbol :
    (n : Nat) → (Fin n → Smt.Uflia.SortCode Empty) → Smt.Uflia.SortCode Empty → Type where
  | int (index : Nat) : Symbol 0 Fin.elim0 .int
  | bool (index : Nat) : Symbol 0 Fin.elim0 .bool

/-- The context position and the sort, which determine the symbol. -/
def Symbol.code {n inputs output} : Symbol n inputs output → Nat × Bool
  | .int i => (i, true)
  | .bool i => (i, false)

def signature : Smt.Uflia.Signature Empty := ⟨Symbol⟩

abbrev Formula := Smt.Uflia.Formula signature
abbrev IntTerm := Smt.Uflia.Term signature .int

def intConst (i : Nat) : IntTerm := .app (.uf (Symbol.int i)) (fun j => j.elim0)
def boolConst (i : Nat) : Formula := .app (.uf (Symbol.bool i)) (fun j => j.elim0)

def mkNot (p : Formula) : Formula := .app .not (fun _ => p)
def mkAnd (p q : Formula) : Formula := .app .and (Fin.cases p fun _ => q)
def mkOr (p q : Formula) : Formula := .app .or (Fin.cases p fun _ => q)
def mkIff (p q : Formula) : Formula := .app (.eq .bool) (Fin.cases p fun _ => q)
def mkAdd (a b : IntTerm) : IntTerm := .app .add (Fin.cases a fun _ => b)
def mkSub (a b : IntTerm) : IntTerm := .app .sub (Fin.cases a fun _ => b)
def mkLt (a b : IntTerm) : Formula := .app .lt (Fin.cases a fun _ => b)
def mkLe (a b : IntTerm) : Formula := .app .le (Fin.cases a fun _ => b)
def mkEq (a b : IntTerm) : Formula := .app (.eq .int) (Fin.cases a fun _ => b)

/-- Integer constants are named by their context position, for the arithmetic checker. -/
def key {s : Smt.Uflia.SortCode Empty} (p : Smt.Uflia.Term signature s) : Option Nat :=
  match p with
  | .app (.uf symbol) _ =>
    match (show Symbol _ _ _ from symbol) with
    | .int i => some i
    | .bool _ => none
  | _ => none

/-! ## Domain evidence and reification -/

/-- Declared constants with their sorts, in hypothesis order. -/
abbrev Context := List (BindingId × Kind)

/-- `c \in Int` at the pinned `Integers` member, or `c \in BOOLEAN`, for a rigid `c`. -/
def domain? : Term → Option (BindingId × Kind)
  | .mem false (.rigid id) (.external set 0 _ []) =>
    if IntegerSource.operatorAt set = some .integers then some (id, .int) else none
  | .mem false (.rigid id) .booleanSet => some (id, .bool)
  | _ => none

/-- The typing context: the domain hypotheses, in order. -/
def context (hypotheses : List Term) : Context := hypotheses.filterMap domain?

/-- Integer terms: typed integer constants, numerals and the pinned `+` and `-`. -/
def reifyInt (ctx : Context) : Term → Option IntTerm
  | .rigid id => intConst <$> ctx.idxOf? (id, .int)
  | .numeral n => some (Smt.Uflia.Term.integer n)
  | .external id 2 _ [a, b] =>
    match IntegerSource.operatorAt id, reifyInt ctx a, reifyInt ctx b with
    | some .add, some a, some b => some (mkAdd a b)
    | some .sub, some a, some b => some (mkSub a b)
    | _, _, _ => none
  | _ => none

/-- Boolean skeletons over typed Boolean constants and pinned integer comparisons. -/
def reifyBool (ctx : Context) : Term → Option Formula
  | .boolean b => some (Smt.Uflia.Term.boolean b)
  | .rigid id => boolConst <$> ctx.idxOf? (id, .bool)
  | .not t => mkNot <$> reifyBool ctx t
  | .logic op l r =>
    match reifyBool ctx l, reifyBool ctx r with
    | some l, some r => some <| match op with
      | .and => mkAnd l r
      | .or => mkOr l r
      | .implies => mkOr (mkNot l) r
      | .equiv => mkIff l r
    | _, _ => none
  | .eq negated l r =>
    match reifyInt ctx l, reifyInt ctx r with
    | some l, some r => some (if negated then mkNot (mkEq l r) else mkEq l r)
    | _, _ => none
  | .external id 2 _ [a, b] =>
    match IntegerSource.operatorAt id, reifyInt ctx a, reifyInt ctx b with
    | some .lt, some a, some b => some (mkLt a b)
    | some .le, some a, some b => some (mkLe a b)
    | some .gt, some a, some b => some (mkLt b a)
    | some .ge, some a, some b => some (mkLe b a)
    | _, _, _ => none
  | _ => none

/-! ## Source obligations -/

/-- Hypotheses and a goal, lowered in the integer profile. -/
structure Obligation where
  hypotheses : List Term
  goal : Term
  deriving Repr

/-- Evaluation in the tagged interpretation of one policy. Admitted terms bind no witness. -/
noncomputable def eval (policy : Policy.{u}) (v : Valuation Value.{u}) (t : Term) : Value.{u} :=
  t.eval policy.operations policy.booleans (IntegerSource.external policy) v
    (fun _ => Value.set .empty)

/-- A term evaluates to tagged `TRUE`. -/
def Holds (policy : Policy.{u}) (v : Valuation Value.{u}) (t : Term) : Prop :=
  eval policy v t = policy.booleans.trueValue

/-- Every valuation satisfying the hypotheses satisfies the goal, in one policy. -/
def Obligation.Valid (o : Obligation) (policy : Policy.{u}) : Prop :=
  ∀ v : Valuation Value.{u}, (∀ h ∈ o.hypotheses, Holds policy v h) → Holds policy v o.goal

/-- A value of the declared sort. -/
def Kind.Has : Kind → Value.{u} → Prop
  | .int, x => ∃ a : Int, x = Value.integer a
  | .bool, x => ∃ b : Bool, x = Value.boolean b

/-- Every declared constant has a value of its sort. -/
def Typed (ctx : Context) (v : Valuation Value.{u}) : Prop :=
  ∀ p ∈ ctx, p.2.Has (v.rigid p.1)

/-- The UFLIA model read off a valuation: context position `i` takes the integer or Boolean
value of its constant. Values of another sort read as `0` or `false`; `Typed` excludes them. -/
noncomputable def model (ctx : Context) (v : Valuation Value.{u}) : Smt.Uflia.Model signature where
  carriers := Smt.Uflia.Carriers.trivial Empty
  operation {_ _ _} symbol _ :=
    match (show Symbol _ _ _ from symbol) with
    | .int i => ((ctx[i]?).bind fun p => (v.rigid p.1).asInt).getD 0
    | .bool i => ((ctx[i]?).bind fun p => (v.rigid p.1).asBool).getD false

/-! ## Assignments

A countervaluation is easiest to give as an assignment of integers and Booleans to the declared
constants. `assignmentValuation` is the valuation it denotes, and `assignmentModel` the UFLIA
model it gives, which the kernel evaluates (`Thms`: `not_valid_of_assignment`). -/

/-- The valuation of an assignment: a constant declared `Int` in `ctx` takes `ints id`, every
other constant `bools id`. -/
def assignmentValuation (ctx : Context) (ints : BindingId → Int) (bools : BindingId → Bool) :
    Valuation Value.{u} where
  rigid id := if (id, Kind.int) ∈ ctx then Value.integer (ints id) else Value.boolean (bools id)
  flexible _ := Value.boolean false

/-- The UFLIA model of an assignment: context position `i` takes the assigned value of its
constant at its declared sort, and `0` or `false` at the other sort. -/
def assignmentModel (ctx : Context) (ints : BindingId → Int) (bools : BindingId → Bool) :
    Smt.Uflia.Model signature where
  carriers := Smt.Uflia.Carriers.trivial Empty
  operation {_ _ _} symbol _ :=
    match (show Symbol _ _ _ from symbol) with
    | .int i =>
      match ctx[i]? with
      | some (id, .int) => ints id
      | _ => 0
    | .bool i =>
      match ctx[i]? with
      | some (id, .bool) => bools id
      | _ => false

inductive Error where
  | unsupportedHypothesis (index : Nat)
  | unsupportedGoal
  deriving DecidableEq, Repr

/-- Encode the non-domain hypotheses in order; domain hypotheses are skipped. -/
def encodeHypotheses (ctx : Context) : List Term → Nat → Except Error (List Formula)
  | [], _ => .ok []
  | h :: hs, i =>
    match domain? h with
    | some _ => encodeHypotheses ctx hs (i + 1)
    | none =>
      match reifyBool ctx h with
      | some φ => (φ :: ·) <$> encodeHypotheses ctx hs (i + 1)
      | none => .error (.unsupportedHypothesis i)

/-- The typing context and the UFLIA assertions: encoded hypotheses, then the negated goal. -/
structure Problem where
  context : Context
  assertions : Smt.Uflia.Problem signature

def encode (o : Obligation) : Except Error Problem := do
  let ctx := context o.hypotheses
  let premises ← encodeHypotheses ctx o.hypotheses 0
  let some goal := reifyBool ctx o.goal | .error .unsupportedGoal
  return ⟨ctx, premises ++ [mkNot goal]⟩

/-- An obligation for which the encoder produced a problem. -/
structure Admitted where
  obligation : Obligation
  problem : Problem
  encoded : encode obligation = .ok problem

def admit (o : Obligation) : Except Error Admitted :=
  match h : encode o with
  | .ok problem => .ok ⟨o, problem, h⟩
  | .error e => .error e

end Silmaril.Logic.Temporal.TLA.Smt.Integer
