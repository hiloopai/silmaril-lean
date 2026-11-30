module

public import Init.Data.List.TakeDrop

/-! A pull-to-push protocol for finite, immutable input with one explicit EOF push. -/

@[expose] public section
namespace Silmaril.Tokens.Driver

/-- An ordinary token pairs its semantic value with a half-open range in the original input. -/
structure Located (Token : Type) where
  value : Token
  start : Nat
  stop : Nat
  deriving Repr, DecidableEq

def Located.original {T α : Type} (token : Located T) (input : List α) : List α :=
  (input.drop token.start).take (token.stop - token.start)

/-- The source suffix starts at `committed`. `inspected` also includes any lookahead
or buffered input. The lexer state may change even when neither offset moves. -/
structure Cursor (Lexer : Type) where
  lexer : Lexer
  committed : Nat
  inspected : Nat
  deriving Repr, DecidableEq

def Cursor.unused {L α : Type} (cursor : Cursor L) (input : List α) : List α :=
  input.drop cursor.committed

inductive Lexeme (Token LexError : Type) where
  | pending
  | token (token : Located Token)
  | end
  | error (cause : LexError)
  deriving Repr, DecidableEq

inductive PullResult (Token LexError Resource : Type) where
  | lex (reply : Lexeme Token LexError)
  | resource (cause : Resource)
  deriving Repr, DecidableEq

/-- A logical specification over one immutable source. Rank measures remaining
work across successful pulls that can continue, including zero-width suspension. -/
structure Tokenizer (α L T E : Type) where
  step : List α → Cursor L → Lexeme T E → Cursor L → Prop
  rank : List α → Cursor L → Nat

variable {α L T E F R C P SO PO : Type}

/-- A pull commits a prefix and may inspect further ahead within the same source. -/
def Cursor.Advances (before after : Cursor L) (input : List α) : Prop :=
  before.committed ≤ after.committed ∧ before.inspected ≤ after.inspected ∧
  after.committed ≤ after.inspected ∧ after.inspected ≤ input.length

def Tokenizer.ValidStep (lexer : Tokenizer α L T E) (input : List α)
    (before : Cursor L) (reply : Lexeme T E) (after : Cursor L) : Prop :=
  before.Advances after input ∧ lexer.step input before reply after ∧
  match reply with
  | .token token =>
    before.committed ≤ token.start ∧ token.start < token.stop ∧ token.stop ≤ after.committed ∧
      lexer.rank input after < lexer.rank input before
  | .pending => lexer.rank input after < lexer.rank input before
  | .end => after.committed = input.length
  | .error _ => True

def Tokenizer.Allows (lexer : Tokenizer α L T E) (input : List α)
    (before : Cursor L) (reply : PullResult T E R) (after : Cursor L) : Prop :=
  match reply with
  | .lex lexeme => lexer.ValidStep input before lexeme after
  | .resource _ =>
    before.Advances after input ∧ after.committed = before.committed ∧ after.lexer = before.lexer

/-- Successful logical tokenization, including physical end. Each step obeys the
same range, suffix and progress constraints as a source return. -/
inductive Tokenizer.Lexes (lexer : Tokenizer α L T E) (input : List α) :
    Cursor L → List (Located T) → Cursor L → Prop where
  | end {before after} (step : lexer.ValidStep input before .end after) :
      lexer.Lexes input before [] after
  | pending {before middle tokens after} (step : lexer.ValidStep input before .pending middle)
      (rest : lexer.Lexes input middle tokens after) :
      lexer.Lexes input before tokens after
  | token {before token middle tokens after} (step : lexer.ValidStep input before (.token token) middle)
      (rest : lexer.Lexes input middle tokens after) :
      lexer.Lexes input before (token :: tokens) after

inductive PushResult (Error Resource : Type) where
  | shifted
  | accepted
  | syntax (cause : Error)
  | semantic (cause : Error)
  | resource (cause : Resource)
  deriving Repr, DecidableEq

/-- Per-call source semantics over resumable state. Observations can include read
and effect receipts. Source resource failure is separate from lexical failure. -/
abbrev Next (State Token LexError Resource Observation : Type) :=
  State → PullResult Token LexError Resource → State → List Observation → Prop

/-- A token-only parser interface. `none` is the driver's explicit EOF push.
Parser state contains any semantic result and effects exposed by the parser. -/
abbrev Push (State Token Error Resource Observation : Type) :=
  Option (Located Token) → State → PushResult Error Resource → State → List Observation → Prop

/-- Token-level acceptance by shifts followed by one accepted EOF. -/
inductive Accepts (push : Push P T F R PO) : P → List (Located T) → P → List (List PO) → Prop where
  | eof {before after events} (call : push none before .accepted after events) : Accepts push before [] after [events]
  | token {token before middle events tokens after trace} (call : push (some token) before .shifted middle events)
      (rest : Accepts push middle tokens after trace) :
      Accepts push before (token :: tokens) after (events :: trace)

inductive Stop (LexError ParseError Resource : Type) where
  | accepted
  | lexical (cause : LexError)
  | syntax (cause : ParseError)
  | semantic (cause : ParseError)
  | sourceResource (cause : Resource)
  | parserResource (cause : Resource)
  | invalidResponse
  deriving Repr, DecidableEq

/-- Only an ordinary shift continues. Ordinary-token acceptance and an EOF shift
are incompatible with this whole-input policy. -/
def disposition (input : Option (Located T)) : PushResult F R → Option (Stop E F R)
  | .shifted => if input.isSome then none else some .invalidResponse
  | .accepted => some (if input.isSome then .invalidResponse else .accepted)
  | .syntax cause => some (.syntax cause)
  | .semantic cause => some (.semantic cause)
  | .resource cause => some (.parserResource cause)

/-- Retain each call boundary, including unsuccessful returns. Effects within
each batch retain provider order. -/
inductive Event (T E F R SO PO : Type) where
  | pull (reply : PullResult T E R) (events : List SO)
  | push (input : Option (Located T)) (reply : PushResult F R) (events : List PO)
  deriving Repr, DecidableEq

/-- The driver's complete finite executions. Every performed pull and push
appears in the trace. Terminal branches cannot perform another call. -/
inductive Runs (next : Next C T E R SO) (push : Push C T F R PO) :
    C → List (Event T E F R SO PO) → Stop E F R → C → Prop where
  | lexical {before cause after events} (pull : next before (.lex (.error cause)) after events) :
      Runs next push before [.pull (.lex (.error cause)) events] (.lexical cause) after
  | resource {before cause after events} (pull : next before (.resource cause) after events) :
      Runs next push before [.pull (.resource cause) events] (.sourceResource cause) after
  | pending {before middle events trace result after} (pull : next before (.lex .pending) middle events)
      (rest : Runs next push middle trace result after) :
      Runs next push before (.pull (.lex .pending) events :: trace) result after
  | eof {before middle reads reply after effects result} (pull : next before (.lex .end) middle reads)
      (call : push none middle reply after effects)
      (stops : disposition (none : Option (Located T)) reply = some result) :
      Runs next push before [.pull (.lex .end) reads, .push none reply effects] result after
  | stop {before token middle reads reply after effects result} (pull : next before (.lex (.token token)) middle reads)
      (call : push (some token) middle reply after effects)
      (stops : disposition (some token) reply = some result) :
      Runs next push before
        [.pull (.lex (.token token)) reads, .push (some token) reply effects] result after
  | shift {before token middle reads resume effects trace result after} (pull : next before (.lex (.token token)) middle reads)
      (call : push (some token) middle .shifted resume effects)
      (rest : Runs next push resume trace result after) :
      Runs next push before
        (.pull (.lex (.token token)) reads :: .push (some token) .shifted effects :: trace)
        result after

/-- Shared handoff state, possibly ghost. The grant covers the whole push,
including reductions with the same lookahead. Parser-owned references surviving
a push belong in the parser representation, outside the outstanding grant. -/
structure Port (C T : Type) where
  ready : C → Prop
  offered : Option (Located T) → C → Prop
  exclusive : ∀ {c input}, ready c → offered input c → False
  unique : ∀ {c a b}, offered a c → offered b c → a = b

def Port.afterPull (port : Port C T) (reply : PullResult T E R) (after : C) : Prop :=
  match reply with
  | .lex (.token token) => port.offered (some token) after
  | .lex .end => port.offered none after
  | _ => port.ready after

def Port.admitNext (port : Port C T) (next : Next C T E R SO) : Next C T E R SO :=
  fun before reply after events => port.ready before ∧ next before reply after events

def Port.admitPush (port : Port C T) (push : Push C T F R PO) : Push C T F R PO :=
  fun input before reply after events => port.offered input before ∧ push input before reply after events

/-- Logical observation policy for a source call, kept separate from tokenization.
It can constrain read receipts, buffering effects and the source resource policy. -/
abbrev SourceObserves (L T E R SO : Type) :=
  Cursor L → PullResult T E R → Cursor L → List SO → Prop

/-- Independent source refinement. Representation accounts for effects on the
source and for the accuracy of the offsets and original token slices. -/
structure SourceRefines (lexer : Tokenizer α L T E) (input : List α) (port : Port C T)
    (next : Next C T E R SO) (rep : Cursor L → C → Prop)
    (observes : SourceObserves L T E R SO) : Prop where
  returns : ∀ {cursor before reply after events},
    rep cursor before → port.ready before → next before reply after events →
    ∃ cursor', lexer.Allows input cursor reply cursor' ∧ observes cursor reply cursor' events ∧
      rep cursor' after ∧ port.afterPull reply after
  total : ∀ {cursor before}, rep cursor before → port.ready before →
    ∃ reply after events, next before reply after events

/-- Independent parser refinement, with no reference to the source or tokenizer. -/
structure ParserRefines (port : Port C T) (push : Push C T F R PO) (spec : Push P T F R PO)
    (rep : P → C → Prop) : Prop where
  returns : ∀ {parser token before reply after events},
    rep parser before → port.offered token before → push token before reply after events →
    ∃ parser', spec token parser reply parser' events ∧ rep parser' after ∧ port.ready after
  total : ∀ {parser token before}, rep parser before → port.offered token before →
    ∃ reply after events, push token before reply after events

/-- Each provider frames the other's representation at admitted call boundaries. -/
structure Frames (port : Port C T) (next : Next C T E R SO) (push : Push C T F R PO)
    (source : Cursor L → C → Prop) (parser : P → C → Prop) : Prop where
  pull : ∀ {p before reply after events}, parser p before →
    port.admitNext next before reply after events → parser p after
  push : ∀ {l token before reply after events}, source l before →
    port.admitPush push token before reply after events → source l after

/-- The specification reuses the sequencing protocol and keeps the local semantics
independent. Source observations are retained on the trace alongside logical pulls. -/
def Tokenizer.liftNext (lexer : Tokenizer α L T E) (input : List α)
    (observes : SourceObserves L T E R SO) :
    Next (Cursor L × P) T E R SO :=
  fun before reply after events => lexer.Allows input before.1 reply after.1 ∧
    after.2 = before.2 ∧ observes before.1 reply after.1 events

def liftPush (push : Push P T F R PO) : Push (Cursor L × P) T F R PO :=
  fun token before reply after events => push token before.2 reply after.2 events ∧ after.1 = before.1

end Silmaril.Tokens.Driver
