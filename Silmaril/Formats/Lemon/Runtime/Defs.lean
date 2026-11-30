module

public import Init

/-! A fixed-depth Lemon push engine with `YYNOERRORRECOVERY` and no error symbol.
The grammar machine chooses actions and the handler gives those actions meaning. -/

@[expose] public section

namespace Silmaril.Formats.Lemon.Runtime

/-- End of input has major code zero in C and still carries a minor argument. -/
inductive Input (Symbol Token : Type) where
  | token (major : Symbol) (minor : Token)
  | eof (minor : Token)
  deriving Repr, DecidableEq

structure Entry (Control Symbol Value : Type) where
  /-- A state or the pending reduction of a shift-reduce action. -/
  control : Control
  major : Symbol
  minor : Value
  deriving Repr, DecidableEq

structure Parser (Context Extra Control Symbol Value : Type) where
  context : Context
  /-- Init does not initialize an extra-argument field. Feed stores its argument first. -/
  lastExtra : Option Extra
  /-- Top first. The permanent sentinel is implicit and owns no semantic value. -/
  stack : List (Entry Control Symbol Value)
  deriving Repr, DecidableEq

def Parser.init {C A K S V : Type} (context : C) : Parser C A K S V :=
  ⟨context, none, []⟩

inductive Decision (Control Rule : Type) where
  | shift (target : Control)
  | reduce (rule : Rule) (arity : Nat)
  | accept
  | error
  /-- An unsupported or inconsistent machine configuration. -/
  | invalid
  deriving DecidableEq

structure Machine (Control Symbol Rule Token Value : Type) where
  initial : Control
  decide : Control → Input Symbol Token → Decision Control Rule
  shiftValue : Token → Value
  lhs : Rule → Symbol
  goto : Rule → Control → Control
  /-- The executable interpreter checks targets before committing a shift or reduction. -/
  validTarget : Control → Bool := fun _ => true

/-- Abstract effects. Context and extra-argument bindings are stable in this profile.
The world can change, including the resources or data referenced by those bindings. -/
structure Handler (C A K S R T V W O : Type) where
  reduce : C → A → R → List (Entry K S V) → Input S T → W → V → W → List O → Prop
  /-- The accept hook has the bindings, with no root or lookahead argument. -/
  accept : C → A → W → W → List O → Prop
  syntaxError : C → A → Input S T → W → W → List O → Prop
  discardInput : C → A → Input S T → W → W → List O → Prop
  overflow : C → A → W → W → List O → Prop
  /-- Relinquish a live stack entry. This may run a destructor or do nothing,
  according to its major symbol. Cleanup before the first feed has no extra argument. -/
  discard : C → Option A → Entry K S V → W → W → List O → Prop

inductive Event (Symbol Rule Observation : Type) where
  | shift (major : Symbol)
  | reduce (rule : Rule)
  | accept
  | syntaxError
  | discardInput
  | overflow
  | discard (major : Symbol)
  | effect (observation : Observation)
  deriving Repr, DecidableEq

variable {C A K S R T V W O : Type}

/-- The template relinquishes stack entries in top-to-bottom order. -/
inductive Cleanup (handler : Handler C A K S R T V W O) (context : C) (extra : Option A) :
    List (Entry K S V) → W → W → List (Event S R O) → Prop where
  | nil (world : W) : Cleanup handler context extra [] world world []
  | cons {entry : Entry K S V} {stack : List (Entry K S V)} {before middle after : W}
      {effects : List O} {events : List (Event S R O)}
      (discard : handler.discard context extra entry before middle effects)
      (rest : Cleanup handler context extra stack middle after events) :
      Cleanup handler context extra (entry :: stack) before after
        (.discard entry.major :: effects.map Event.effect ++ events)

def Machine.top (machine : Machine K S R T V) (stack : List (Entry K S V)) : K :=
  (stack.head?.map Entry.control).getD machine.initial

/-- A feed runs zero or more reductions against the same lookahead, then returns.
Capacity counts entries including the sentinel. The relation describes finite returns. -/
inductive Feed (machine : Machine K S R T V) (handler : Handler C A K S R T V W O)
    (capacity : Nat) (context : C) (extra : A) (input : Input S T) :
    List (Entry K S V) → W → List (Entry K S V) → W → List (Event S R O) → Prop where
  | shift {major : S} {minor : T} {target : K} {stack : List (Entry K S V)} {world : W}
      (token : input = .token major minor) (room : stack.length + 1 < capacity)
      (action : machine.decide (machine.top stack) input = .shift target) :
      Feed machine handler capacity context extra input stack world
        (⟨target, major, machine.shiftValue minor⟩ :: stack) world [.shift major]
  | reduce {rule : R} {arity : Nat} {stack : List (Entry K S V)} {before middle after : W}
      {value : V} {out : List (Entry K S V)} {effects : List O} {events : List (Event S R O)}
      (action : machine.decide (machine.top stack) input = .reduce rule arity)
      (enough : arity ≤ stack.length) (room : (stack.drop arity).length + 1 < capacity)
      (apply : handler.reduce context extra rule (stack.take arity) input before value middle effects)
      (rest : Feed machine handler capacity context extra input
        (⟨machine.goto rule (machine.top (stack.drop arity)), machine.lhs rule, value⟩ ::
          stack.drop arity) middle out after events) :
      Feed machine handler capacity context extra input stack before out after
        (.reduce rule :: effects.map Event.effect ++ events)
  | accept {root : Entry K S V} {before after : W} {effects : List O}
      (action : machine.decide root.control input = .accept)
      (apply : handler.accept context extra before after effects) :
      Feed machine handler capacity context extra input [root] before [] after
        (.accept :: effects.map Event.effect)
  | error {stack : List (Entry K S V)} {before middle after : W} {report discard : List O}
      (action : machine.decide (machine.top stack) input = .error)
      (onError : handler.syntaxError context extra input before middle report)
      (onDiscard : handler.discardInput context extra input middle after discard) :
      Feed machine handler capacity context extra input stack before stack after
        ([.syntaxError] ++ report.map Event.effect ++ [.discardInput] ++ discard.map Event.effect)
  | overflow {stack : List (Entry K S V)} {before middle after : W}
      {events : List (Event S R O)} {effects : List O}
      (full : stack.length + 1 = capacity)
      (action : (∃ major minor target, input = .token major minor ∧
          machine.decide (machine.top stack) input = .shift target) ∨
        (∃ rule, machine.decide (machine.top stack) input = .reduce rule 0))
      (cleanup : Cleanup handler context (some extra) stack before middle events)
      (onOverflow : handler.overflow context extra middle after effects) :
      Feed machine handler capacity context extra input stack before [] after
        (events ++ [.overflow] ++ effects.map Event.effect)

/-- Only the context survives every feed unchanged. Accept and overflow can return
an empty, initialized stack, and a syntax error can leave a nonempty stack. -/
def Push (machine : Machine K S R T V) (handler : Handler C A K S R T V W O)
    (capacity : Nat) (input : Input S T) (extra : A) (before : Parser C A K S V)
    (world : W) (after : Parser C A K S V) (world' : W) (events : List (Event S R O)) : Prop :=
  after.context = before.context ∧ after.lastExtra = some extra ∧
    Feed machine handler capacity before.context extra input before.stack world after.stack world' events

/-- Successive feeds on the same initialized object, including feeds after acceptance. -/
inductive Trace (machine : Machine K S R T V) (handler : Handler C A K S R T V W O)
    (capacity : Nat) :
    List (Input S T × A) → Parser C A K S V → W → Parser C A K S V → W →
      List (Event S R O) → Prop where
  | nil (parser : Parser C A K S V) (world : W) :
      Trace machine handler capacity [] parser world parser world []
  | cons {input : Input S T} {extra : A} {inputs : List (Input S T × A)}
      {before middle after : Parser C A K S V} {world world' world'' : W}
      {events rest : List (Event S R O)}
      (push : Push machine handler capacity input extra before world middle world' events)
      (tail : Trace machine handler capacity inputs middle world' after world'' rest) :
      Trace machine handler capacity ((input, extra) :: inputs) before world after world'' (events ++ rest)

end Silmaril.Formats.Lemon.Runtime
