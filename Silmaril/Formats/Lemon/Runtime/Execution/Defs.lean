module
public import Silmaril.Formats.Lemon.Runtime.Defs

/-! A bounded executable interpreter for functional instances of the push interface. -/
@[expose] public section
namespace Silmaril.Formats.Lemon.Runtime

variable {C A K S R T V W O : Type}

/-- Functional hooks supply a value and effects for the same arguments as the
relational handler. They can model observable semantic effects through the world. -/
structure Hooks (C A K S R T V W O : Type) where
  reduce : C → A → R → List (Entry K S V) → Input S T → W → V × W × List O
  accept : C → A → W → W × List O
  syntaxError : C → A → Input S T → W → W × List O
  discardInput : C → A → Input S T → W → W × List O
  overflow : C → A → W → W × List O
  discard : C → Option A → Entry K S V → W → W × List O

def Hooks.handler (hooks : Hooks C A K S R T V W O) : Handler C A K S R T V W O where
  reduce c a r rhs look w v w' obs := hooks.reduce c a r rhs look w = (v, w', obs)
  accept c a w w' obs := hooks.accept c a w = (w', obs)
  syntaxError c a look w w' obs := hooks.syntaxError c a look w = (w', obs)
  discardInput c a look w w' obs := hooks.discardInput c a look w = (w', obs)
  overflow c a w w' obs := hooks.overflow c a w = (w', obs)
  discard c a entry w w' obs := hooks.discard c a entry w = (w', obs)

inductive Halt where
  | shifted
  | accepted
  | rejected
  | overflow
  | exhausted
  | invalid
  deriving Repr, DecidableEq, BEq

/-- A return of the modeled parser object, including its error and overflow paths. -/
def Halt.returned : Halt → Prop
  | .exhausted | .invalid => False
  | _ => True

structure Report (State W Symbol Rule Observation : Type) where
  halt : Halt
  state : State
  world : W
  events : List (Event Symbol Rule Observation)
  deriving Repr, DecidableEq

/-- Excludes the implicit sentinel, and visits the live stack from top to bottom. -/
def Hooks.cleanup (hooks : Hooks C A K S R T V W O) (context : C) (extra : Option A) :
    List (Entry K S V) → W → W × List (Event S R O)
  | [], world => (world, [])
  | entry :: stack, world =>
    let (middle, effects) := hooks.discard context extra entry world
    let (after, events) := hooks.cleanup context extra stack middle
    (after, .discard entry.major :: effects.map Event.effect ++ events)

def Hooks.onOverflow (hooks : Hooks C A K S R T V W O) (context : C) (extra : A)
    (stack : List (Entry K S V)) (world : W) : Report (List (Entry K S V)) W S R O :=
  let (middle, events) := hooks.cleanup context (some extra) stack world
  let (after, effects) := hooks.overflow context extra middle
  ⟨.overflow, [], after, events ++ [.overflow] ++ effects.map Event.effect⟩

/-- Fuel counts decisions, including the returning decision. Exhaustion retains
the committed prefix (stack, world and events). Only completed reports model Lemon returns.
The stack passed here must fit the fixed capacity, including the sentinel. -/
def runFeed (machine : Machine K S R T V) (hooks : Hooks C A K S R T V W O)
    (capacity : Nat) (context : C) (extra : A) (input : Input S T) :
    Nat → List (Entry K S V) → W → Report (List (Entry K S V)) W S R O
  | 0, stack, world => ⟨.exhausted, stack, world, []⟩
  | fuel + 1, stack, world =>
    let invalid := ⟨.invalid, stack, world, []⟩
    match machine.decide (machine.top stack) input with
    | .invalid => invalid
    | .shift target =>
      match input with
      | .eof _ => invalid
      | .token major minor =>
        if !machine.validTarget target then invalid
        else if stack.length + 1 = capacity then hooks.onOverflow context extra stack world
        else ⟨.shifted, ⟨target, major, machine.shiftValue minor⟩ :: stack, world, [.shift major]⟩
    | .reduce rule arity =>
      if arity > stack.length then invalid
      else
        let rest := stack.drop arity
        if rest.length + 1 = capacity then hooks.onOverflow context extra stack world
        else
          let target := machine.goto rule (machine.top rest)
          if !machine.validTarget target then invalid
          else
            let (value, middle, effects) := hooks.reduce context extra rule (stack.take arity) input world
            let report := runFeed machine hooks capacity context extra input fuel
              (⟨target, machine.lhs rule, value⟩ :: rest) middle
            { report with events := .reduce rule :: effects.map Event.effect ++ report.events }
    | .accept =>
      match stack with
      | [_] =>
        let (after, effects) := hooks.accept context extra world
        ⟨.accepted, [], after, .accept :: effects.map Event.effect⟩
      | _ => invalid
    | .error =>
      let (middle, report) := hooks.syntaxError context extra input world
      let (after, discard) := hooks.discardInput context extra input middle
      ⟨.rejected, stack, after,
        [.syntaxError] ++ report.map Event.effect ++ [.discardInput] ++ discard.map Event.effect⟩

/-- Supply a positive capacity and a fitting input stack. The return records the
per-call argument, even when the parser reports overflow or a syntax error. -/
def runPush (machine : Machine K S R T V) (hooks : Hooks C A K S R T V W O)
    (capacity fuel : Nat) (input : Input S T) (extra : A) (parser : Parser C A K S V) (world : W) :
    Report (Parser C A K S V) W S R O :=
  if parser.stack.length + 1 ≤ capacity then
    let report := runFeed machine hooks capacity parser.context extra input fuel parser.stack world
    ⟨report.halt, ⟨parser.context, some extra, report.state⟩, report.world, report.events⟩
  else ⟨.invalid, parser, world, []⟩

end Silmaril.Formats.Lemon.Runtime
