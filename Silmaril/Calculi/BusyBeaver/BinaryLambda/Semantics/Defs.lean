module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Defs
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.LeftmostReduction

/-! # Full β-reduction and leftmost evaluation of binary lambda terms -/

@[expose] public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda

/-- CSLib's untyped locally nameless terms, with natural numbers for free names. -/
abbrev CSLibTerm := Cslib.LambdaCalculus.LocallyNameless.Untyped.Term Nat

/-- Preserve zero-based indices as bound indices, even in an unscoped term. -/
def toCSLib : Term → CSLibTerm
  | .var index => .bvar index
  | .lam body => .abs (toCSLib body)
  | .app fn arg => .app (toCSLib fn) (toCSLib arg)

/-- Read a CSLib term consisting entirely of bound indices, abstractions and
applications. A named free variable makes the conversion fail. -/
def fromCSLib : CSLibTerm → Option Term
  | .bvar index => some (.var index)
  | .fvar _ => none
  | .abs body => (fromCSLib body).map Term.lam
  | .app fn arg => do
    let fn' ← fromCSLib fn
    let arg' ← fromCSLib arg
    return .app fn' arg'

/-- A single full β-step, using CSLib's locally closed reduction. -/
abbrev BetaStep (source target : Term) : Prop := (toCSLib source).FullBeta (toCSLib target)

/-- Zero or more full β-steps. -/
abbrev BetaSteps := Relation.ReflTransGen BetaStep

/-- A term with no β-redex at any position, including under abstractions. -/
abbrev BetaNormal (term : Term) : Prop := (toCSLib term).BetaNormal

instance (term : Term) : Decidable (BetaNormal term) :=
  inferInstanceAs (Decidable ((toCSLib term).countRedexes = 0))

/-- Contract one leftmost-outermost β-redex in a closed term. Returns `none`
at a full β-normal form or if the input is open. -/
def leftmostStep (term : Term) : Option Term :=
  let source := toCSLib term
  if Closed term then (search (height source) source).bind fromCSLib else none
where
  /-- The maximum number of nodes on a path to a variable. -/
  height : CSLibTerm → Nat
    | .bvar _ | .fvar _ => 1
    | .abs body => height body + 1
    | .app fn arg => max (height fn) (height arg) + 1

  /-- Search the root, then the operator and operand. Under an abstraction,
  open with a fresh name before descending, then close with that name.
  The fuel bounds the search depth. -/
  search : Nat → CSLibTerm → Option CSLibTerm
    | fuel + 1, .abs body =>
      let name := Cslib.fresh body.fv
      (search fuel (body.open' (.fvar name))).map fun body' => .abs (body'.closeRec 0 name)
    | _ + 1, .app (.abs body) arg => some (body.open' arg)
    | fuel + 1, .app fn arg =>
      match search fuel fn with
      | some fn' => some (.app fn' arg)
      | none => (search fuel arg).map (fun arg' => .app fn arg')
    | _, _ => none
  termination_by structural fuel _ => fuel

/-- Perform exactly `steps` contractions. Running past a normal form or
stepping from an open term returns `none`. Zero steps returns the input. -/
def runFor : Nat → Term → Option Term
  | 0, term => some term
  | steps + 1, term => (leftmostStep term).bind (runFor steps)

/-- A closed program halts with `result` after exactly `steps` β-contractions. -/
def HaltsIn (term : Term) (steps : Nat) (result : Term) : Prop :=
  Closed term ∧ runFor steps term = some result ∧ BetaNormal result

instance (term : Term) (steps : Nat) (result : Term) : Decidable (HaltsIn term steps result) :=
  inferInstanceAs (Decidable (Closed term ∧ runFor steps term = some result ∧ BetaNormal result))

/-- A closed program reaches a full β-normal form by leftmost reduction. -/
def Halts (term : Term) : Prop := ∃ steps result, HaltsIn term steps result

end Silmaril.Calculi.BusyBeaver.BinaryLambda
