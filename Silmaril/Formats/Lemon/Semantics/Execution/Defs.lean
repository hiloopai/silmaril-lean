module
public import Silmaril.Formats.Lemon.Semantics.Defs
public import Silmaril.Formats.Lemon.Table.Runtime.Push.Defs

/-! Local interfaces between the grammar derivation and the abstract push interpreter. -/
@[expose] public section
namespace Silmaril.Formats.Lemon.Semantics

open Table (Key Lookahead Production RuleId)
open Table.Runtime (PushControl PushQueries PushTable)
open Silmaril.Formats.Lemon.Runtime (Decision Entry Halt Hooks Input Report runFeed)

variable {T : Type}

abbrev Stack (T : Type) := List (Frame PushControl T)
abbrev RuntimeStack (T : Type) := List (Entry PushControl Key (Tree T))

def Look.input (look : Look T) : Input Key (Token T) :=
  match look with
  | .token item => .token (.terminal (.token item.name)) item
  | .eof payload => .eof ⟨"", payload⟩

/-- Successful return expected at this position in a complete stream. -/
def Look.success : Look T → Halt
  | .token _ => .shifted
  | .eof _ => .accepted

def keyInput (key : Lookahead) : Input Key Unit :=
  match key with
  | .token name => .token (.terminal (.token name)) ()
  | .eof => .eof ()

def Frame.entry (frame : Frame PushControl T) : Entry PushControl Key (Tree T) :=
  let tree := frame.tree.eraseFolds
  ⟨frame.control, tree.major, tree⟩

def Policy.decision (policy : Policy PushControl) (control : PushControl) (look : Lookahead) :
    Decision PushControl RuleId :=
  match (policy.select control look).2 with
  | .shift target => .shift target
  | .reduce id => match policy.production id with
    | some prod => .reduce id prod.rhs.size
    | none => .invalid
  | .accept => .accept
  | .error => .error
  | .invalid => .invalid

/-- Agreement over payload-free keys and local goto cells. The RHS length and
LHS are certified at the production occurrence used by the interpreter. -/
structure QueryAgreement (table : PushQueries) (policy : Policy PushControl) : Prop where
  initial : policy.initial = .lookup (.state 0)
  decide : ∀ control look, table.decide control (keyInput look) = policy.decision control look
  production : ∀ id prod, policy.production id = some prod → table.production id = some prod
  shiftValid : ∀ q look target, (policy.select q look).2 = .shift target →
    table.validTarget target = true
  goto : ∀ q id prod target, policy.production id = some prod →
    policy.goto q prod.lhs = some target →
      table.goto id q = target ∧ table.validTarget target = true

abbrev Agreement (table : PushTable) (policy : Policy PushControl) :=
  QueryAgreement table.queries policy

/-- The abstract syntax interpretation records one observation per reduction.
The raw lookahead is obtained from the callback, including the EOF payload. -/
def syntaxHooksWith (table : PushQueries) :
    Hooks Unit Unit PushControl Key RuleId (Token T) (Tree T) Unit (Look T × Tree T) where
  reduce _ _ id rhs input _ :=
    let lhs := ((table.production id).map Production.lhs).getD ""
    let tree := Tree.node id lhs (rhs.reverse.map Entry.minor)
    let look := match input with | .token _ item => Look.token item | .eof item => .eof item.payload
    (tree, (), [(look, tree)])
  accept _ _ _ := ((), [])
  syntaxError _ _ _ _ := ((), [])
  discardInput _ _ _ _ := ((), [])
  overflow _ _ _ := ((), [])
  discard _ _ _ _ := ((), [])

abbrev SyntaxReport (T : Type) := Report (RuntimeStack T) Unit Key RuleId (Look T × Tree T)

def pushWith (table : PushQueries) (capacity fuel : Nat) (look : Look T) (stack : RuntimeStack T) :
    SyntaxReport T :=
  runFeed (table.machine Tree.leaf) (syntaxHooksWith table) capacity () () look.input fuel stack ()

def Outcome.report (outcome : Outcome PushControl T) (trace : Trace T) : SyntaxReport T :=
  match outcome with
  | .shifted stack => ⟨.shifted, stack.map Frame.entry, (), trace⟩
  | .accepted _ => ⟨.accepted, [], (), trace⟩

def runWith (table : PushQueries) (capacity fuel : Nat) (eof : T) :
    List (Token T) → RuntimeStack T → SyntaxReport T
  | [], stack => pushWith table capacity fuel (.eof eof) stack
  | token :: tokens, stack =>
    let head := pushWith table capacity fuel (.token token) stack
    if head.halt = .shifted then
      let tail := runWith table capacity fuel eof tokens head.state
      { tail with events := head.events ++ tail.events }
    else
      -- A return other than a shift on a token does not complete the stream.
      if head.halt = .accepted then { head with halt := .invalid } else head

abbrev syntaxHooks (table : PushTable) := syntaxHooksWith (T := T) table.queries
abbrev push (table : PushTable) := pushWith (T := T) table.queries
abbrev run (table : PushTable) := runWith (T := T) table.queries

end Silmaril.Formats.Lemon.Semantics
