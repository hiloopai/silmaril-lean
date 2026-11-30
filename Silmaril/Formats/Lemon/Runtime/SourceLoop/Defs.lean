module
public import Silmaril.Formats.Lemon.Runtime.Execution.Defs

/-! A transition model of the pinned Lemon template's `Parse` loop, starting
at the decoded table interface. The stack excludes the permanent sentinel,
and the cursor carries the loop variable `yyact` separately from the stack. -/

@[expose] public section
namespace Silmaril.Formats.Lemon.Runtime.SourceLoop

variable {C A K S R T V W O : Type}

structure Cursor (K S V W : Type) where
  action : K
  stack : List (Entry K S V)
  world : W

/-- A reduction continues with another lookup of the same original input.
The other template arms leave the loop or return directly. -/
inductive Next (K S V W : Type) where
  | again (cursor : Cursor K S V W)
  | stop (halt : Halt) (stack : List (Entry K S V)) (world : W)

/-- One iteration of the no-recovery loop, including the effects of its
callee. Input decoding, table lookup and target validity come from the
decoded machine. Hooks preserve the control fields of the parser object. -/
inductive Step (machine : Machine K S R T V) (handler : Handler C A K S R T V W O)
    (capacity : Nat) (context : C) (extra : A) (input : Input S T) :
    Cursor K S V W → Next K S V W → List (Event S R O) → Prop where
  /-- The rule body gets the RHS entries and original lookahead. The stack
  entry at the base of the RHS supplies the state for the nonterminal lookup.
  Its result is stored both in the replacement entry and in `yyact`. -/
  | reduce {action target : K} {rule : R} {rhs base : List (Entry K S V)}
      {before after : W} {value : V} {effects : List O}
      (select : machine.decide action input = .reduce rule rhs.length)
      (room : rhs ≠ [] ∨ base.length + 1 < capacity)
      (body : handler.reduce context extra rule rhs input before value after effects)
      (next : machine.goto rule (machine.top base) = target)
      (valid : machine.validTarget target = true) :
      Step machine handler capacity context extra input ⟨action, rhs ++ base, before⟩
        (.again ⟨target, ⟨target, machine.lhs rule, value⟩ :: base, after⟩)
        (.reduce rule :: effects.map Event.effect)
  /-- `yy_shift` stores the decoded control (possibly a pending reduction)
  and the original major and minor. Then `Parse` breaks out of the loop. -/
  | shift {action target : K} {major : S} {minor : T} {stack : List (Entry K S V)}
      {world : W}
      (select : machine.decide action input = .shift target)
      (token : input = .token major minor)
      (valid : machine.validTarget target = true)
      (room : stack.length + 1 < capacity) :
      Step machine handler capacity context extra input ⟨action, stack, world⟩
        (.stop .shifted (⟨target, major, machine.shiftValue minor⟩ :: stack) world) [.shift major]
  /-- On shift overflow `yy_shift` rolls back the tentative top before
  destroying the live entries. The incoming value has not been installed. -/
  | shiftOverflow {action target : K} {major : S} {minor : T}
      {stack : List (Entry K S V)} {before middle after : W}
      {events : List (Event S R O)} {effects : List O}
      (select : machine.decide action input = .shift target)
      (token : input = .token major minor)
      (valid : machine.validTarget target = true)
      (full : stack.length + 1 = capacity)
      (pop : Cleanup handler context (some extra) stack before middle events)
      (overflow : handler.overflow context extra middle after effects) :
      Step machine handler capacity context extra input ⟨action, stack, before⟩
        (.stop .overflow [] after) (events ++ [.overflow] ++ effects.map Event.effect)
  /-- An empty RHS can need an additional slot. The capacity check precedes
  the rule body in `Parse`. -/
  | emptyOverflow {action : K} {rule : R} {stack : List (Entry K S V)}
      {before middle after : W} {events : List (Event S R O)} {effects : List O}
      (select : machine.decide action input = .reduce rule 0)
      (full : stack.length + 1 = capacity)
      (pop : Cleanup handler context (some extra) stack before middle events)
      (overflow : handler.overflow context extra middle after effects) :
      Step machine handler capacity context extra input ⟨action, stack, before⟩
        (.stop .overflow [] after) (events ++ [.overflow] ++ effects.map Event.effect)
  /-- `Parse` removes the root and calls `yy_accept` at the sentinel. -/
  | accept {action : K} {root : Entry K S V} {before after : W} {effects : List O}
      (select : machine.decide action input = .accept)
      (accept : handler.accept context extra before after effects) :
      Step machine handler capacity context extra input ⟨action, [root], before⟩
        (.stop .accepted [] after) (.accept :: effects.map Event.effect)
  /-- `YYNOERRORRECOVERY` reports the syntax error, destroys the original
  input and leaves the live stack in place. -/
  | error {action : K} {stack : List (Entry K S V)} {before middle after : W}
      {report discard : List O}
      (select : machine.decide action input = .error)
      (syntaxError : handler.syntaxError context extra input before middle report)
      (destroy : handler.discardInput context extra input middle after discard) :
      Step machine handler capacity context extra input ⟨action, stack, before⟩
        (.stop .rejected stack after)
        ([.syntaxError] ++ report.map Event.effect ++ [.discardInput] ++ discard.map Event.effect)

/-- A finite return of the template loop. The iteration count includes the
returning step. The original input is held fixed through every iteration. -/
inductive Returns (machine : Machine K S R T V) (handler : Handler C A K S R T V W O)
    (capacity : Nat) (context : C) (extra : A) (input : Input S T) :
    Nat → Cursor K S V W → Report (List (Entry K S V)) W S R O → Prop where
  | stop {cursor : Cursor K S V W} {halt : Halt} {stack : List (Entry K S V)} {world : W}
      {events : List (Event S R O)}
      (step : Step machine handler capacity context extra input cursor (.stop halt stack world) events) :
      Returns machine handler capacity context extra input 1 cursor ⟨halt, stack, world, events⟩
  | again {cursor next : Cursor K S V W} {count : Nat} {events : List (Event S R O)}
      {tail : Report (List (Entry K S V)) W S R O}
      (step : Step machine handler capacity context extra input cursor (.again next) events)
      (rest : Returns machine handler capacity context extra input count next tail) :
      Returns machine handler capacity context extra input (count + 1) cursor
        { tail with events := events ++ tail.events }

/-- Entry to `Parse` stores the per-call argument and loads the top
control into `yyact` (the sentinel control on an empty live stack). -/
def Push (machine : Machine K S R T V) (handler : Handler C A K S R T V W O)
    (capacity : Nat) (input : Input S T) (extra : A) (parser : Parser C A K S V) (world : W)
    (count : Nat) (report : Report (Parser C A K S V) W S R O) : Prop :=
  parser.stack.length + 1 ≤ capacity ∧
    ∃ tail, Returns machine handler capacity parser.context extra input count
      ⟨machine.top parser.stack, parser.stack, world⟩ tail ∧
      report = ⟨tail.halt, ⟨parser.context, some extra, tail.state⟩, tail.world, tail.events⟩

end Silmaril.Formats.Lemon.Runtime.SourceLoop
