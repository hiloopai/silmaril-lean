module

import Silmaril.Formats.Lemon.Runtime.TokenSource.Thms
import Silmaril.Semantics.Tokens.Driver.Thms
import Silmaril.Semantics.Tokens.Driver.Operations.Thms

namespace Silmaril.Formats.Lemon.Runtime.TokenSource.Tests

open Silmaril.Tokens.Driver

-- The lexer yields one token per byte. Its first resume consumes an empty chunk.
-- The parser accepts exactly one 'A'. A shift copies the original byte's offset.
private def lexer : Tokenizer Nat Bool Bool Empty where
  rank input c := 2 * (input.length - c.committed) + if c.lexer then 1 else 0
  step input c reply d :=
    match reply with
    | .pending => c.lexer = true ∧ d = { c with lexer := false }
    | .end => c.lexer = false ∧ input[c.committed]? = none ∧ d = c
    | .token t => c.lexer = false ∧
      ∃ byte, input[c.committed]? = some byte ∧ t = ⟨byte == 65, c.committed, c.committed + 1⟩ ∧
        d.lexer = false ∧ d.committed = t.stop
    | .error e => nomatch e

private def scan (input : List Nat) (c : Cursor Bool) : PullResult Bool Empty Unit × Cursor Bool :=
  if c.lexer then (.lex .pending, { c with lexer := false })
  else match input[c.committed]? with
    | none => (.lex .end, c)
    | some byte => (.lex (.token ⟨byte == 65, c.committed, c.committed + 1⟩),
        ⟨false, c.committed + 1, max c.inspected (min (c.committed + 2) input.length)⟩)

private def observes (input : List Nat) : SourceObserves Bool Bool Empty Unit Nat :=
  fun c _ d reads => reads = (input.drop c.inspected).take (d.inspected - c.inspected)

private theorem scan_valid (input : List Nat) (c : Cursor Bool)
    (cursorOK : c.committed ≤ c.inspected ∧ c.inspected ≤ input.length) :
    lexer.Allows input c (scan input c).1 (scan input c).2 ∧
      (scan input c).2.committed ≤ (scan input c).2.inspected ∧
      (scan input c).2.inspected ≤ input.length := by
  obtain ⟨ordered, fit⟩ := cursorOK
  cases pending : c.lexer
  · cases atPos : input[c.committed]? with
    | none =>
      have exhausted : input.length ≤ c.committed := by
        by_cases bound : c.committed < input.length
        · simp [List.getElem?_eq_getElem bound] at atPos
        · omega
      simp [scan, pending, atPos, Tokenizer.Allows, Tokenizer.ValidStep, Cursor.Advances, lexer]
      omega
    | some byte =>
      have bound := (List.getElem?_eq_some_iff.mp atPos).choose
      simp [scan, pending, atPos, Tokenizer.Allows, Tokenizer.ValidStep, Cursor.Advances, lexer]
      omega
  · simp [scan, pending, Tokenizer.Allows, Tokenizer.ValidStep, Cursor.Advances, lexer, ordered, fit]

private def machine : Machine Nat Bool Unit Nat Nat where
  initial := 0
  decide
    | 0, .token true _ => .shift 1
    | 1, .eof _ => .reduce () 1
    | 2, .eof _ => .accept
    | _, _ => .error
  shiftValue := id
  lhs := fun _ => true
  goto := fun _ _ => 2

private def hooks : Hooks Unit Unit Nat Bool Unit Nat Nat Nat Nat where
  reduce _ _ _ rhs _ world :=
    let offset := (rhs.head?.map (·.minor)).getD 0
    (offset, world + 1, [offset])
  accept _ _ world := (world, [world])
  syntaxError _ _ _ world := (world, [])
  discardInput _ _ _ world := (world, [])
  overflow _ _ world := (world, [])
  discard _ _ _ world := (world, [])

private def tokenCall (t : Located Bool) : TokenCall Bool Nat Unit := ⟨t.value, t.start, ()⟩
private abbrev Parsed := Parser Unit Unit Nat Bool Nat × Nat
private abbrev Effect := Runtime.Event Bool Unit Nat

private structure State where
  cursor : Cursor Bool
  grant : Option (Option (Located Bool))
  parsed : Parsed

private def port : Port State Bool where
  ready c := c.grant = none
  offered token c := c.grant = some token
  exclusive ready offer := by rw [ready] at offer; cases offer
  unique first second := Option.some.inj (first.symm.trans second)

private def grant : PullResult Bool Empty Unit → Option (Option (Located Bool))
  | .lex (.token t) => some (some t)
  | .lex .end => some none
  | _ => none

private theorem grants (reply : PullResult Bool Empty Unit) (s : State) :
    port.afterPull reply { s with grant := grant reply } := by
  cases reply with
  | resource => rfl
  | lex reply => cases reply <;> rfl

private def next (input : List Nat) : Next State Bool Empty Unit Nat :=
  fun before reply after reads =>
    let (seen, cursor) := scan input before.cursor
    reply = seen ∧ after = { before with cursor := cursor, grant := grant seen } ∧
      observes input before.cursor seen cursor reads

private def sourceRep (input : List Nat) (c : Cursor Bool) (s : State) : Prop :=
  c = s.cursor ∧ c.committed ≤ c.inspected ∧ c.inspected ≤ input.length

private theorem sourceRefines (input : List Nat) :
    SourceRefines lexer input port (next input) (sourceRep input) (observes input) where
  returns := by
    intro c before reply after reads rep _ step
    obtain ⟨rfl, rfl, obs⟩ := step
    obtain ⟨rfl, ordered, fit⟩ := rep
    obtain ⟨valid, ordered', fit'⟩ := scan_valid input before.cursor ⟨ordered, fit⟩
    exact ⟨_, valid, obs, ⟨rfl, ordered', fit'⟩, grants _ { before with cursor := (scan input before.cursor).2 }⟩
  total := by
    intro _ _ _ _
    exact ⟨_, _, _, rfl, rfl, rfl⟩

private def spec := push machine hooks.handler 2 2 tokenCall 0 ()

private def execute (input : Option (Located Bool)) (p : Parsed) :
    PushReport Unit Unit Nat Bool Unit Nat Nat Nat :=
  let args := encode tokenCall 0 () input
  runPush machine hooks 2 2 args.1 args.2 p.1 p.2

private def parser : Silmaril.Tokens.Driver.Push State Bool Unit Unit Effect :=
  fun token before reply after effects =>
    let report := execute token before.parsed
    pushResult report.halt = some reply ∧
      after = { before with parsed := (report.state, report.world), grant := none } ∧
      effects = report.events

private def fits (p : Parsed) : Prop :=
  p.1.stack = [] ∨ ∃ offset, p.1.stack = [⟨1, true, offset⟩]

private def parserRep (p : Parsed) (s : State) : Prop := p = s.parsed ∧ fits p

private theorem execute_returns (p : Parsed) (fit : fits p) (token : Option (Located Bool)) :
    (pushResult (execute token p).halt).isSome = true ∧
      fits ((execute token p).state, (execute token p).world) := by
  rcases fit with empty | ⟨offset, live⟩ <;> cases token with
  | none =>
    simp [execute, encode, runPush, runFeed, machine, Machine.top, hooks,
      pushResult, fits, *]
  | some token =>
    cases value : token.value <;>
      simp [execute, encode, tokenCall, TokenCall.input, runPush, runFeed, machine, Machine.top,
        hooks, pushResult, fits, *]

private theorem parserRefines : ParserRefines port parser spec parserRep where
  returns := by
    intro p token before reply after events rep _ step
    obtain ⟨kind, rfl, rfl⟩ := step
    obtain ⟨rfl, fit⟩ := rep
    exact ⟨_, push_of_runPush hooks token before.parsed kind,
      ⟨rfl, (execute_returns before.parsed fit token).2⟩, rfl⟩
  total := by
    intro p token before rep _
    obtain ⟨rfl, fit⟩ := rep
    have yes := (execute_returns before.parsed fit token).1
    cases h : pushResult (execute token before.parsed).halt with
    | none => simp [h] at yes
    | some reply => exact ⟨reply, _, _, h, rfl, rfl⟩

private theorem frames (input : List Nat) :
    Frames port (next input) parser (sourceRep input) parserRep where
  pull _ := by rintro ⟨_, _, rfl, _⟩; assumption
  push _ := by rintro ⟨_, _, rfl, _⟩; assumption

private def initial : State := ⟨⟨true, 0, 0⟩, none, (.init (), 0)⟩
private def a : Located Bool := ⟨true, 0, 1⟩
private def bang : Located Bool := ⟨false, 0, 1⟩

private def acceptedRun : List (Silmaril.Tokens.Driver.Event Bool Empty Unit Unit Nat Effect) :=
  [.pull (.lex .pending) [], .pull (.lex (.token a)) [65], .push (some a) .shifted [.shift true],
    .pull (.lex .end) [], .push none .accepted [.reduce (), .effect 0, .accept, .effect 1]]

private def final : State := ⟨⟨false, 1, 1⟩, none, (⟨(), some (), []⟩, 1)⟩

private theorem success : Runs (next [65]) parser initial acceptedRun .accepted final :=
  .pending ⟨rfl, rfl, rfl⟩
    (.shift ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ (.eof ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl))

example :
    let bag := BagRunner.ofReturns (next [65]) parser
    Runs bag.next bag.push initial acceptedRun .accepted final := by
  simpa using success

-- Source-observation batches include the buffered second byte. The unused suffix
-- begins at offset one and includes that byte. There is no read or EOF after rejection.
private def rejectedRun : List (Silmaril.Tokens.Driver.Event Bool Empty Unit Unit Nat Effect) :=
  [.pull (.lex .pending) [], .pull (.lex (.token bang)) [33, 65],
    .push (some bang) (.syntax ()) [.syntaxError, .discardInput]]

private def rejected : State := ⟨⟨false, 1, 2⟩, none, (⟨(), some (), []⟩, 0)⟩

private theorem earlyStop : Runs (next [33, 65, 65]) parser initial rejectedRun (.syntax ()) rejected :=
  .pending ⟨rfl, rfl, rfl⟩ (.stop ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl)

example :
    ∃ tokens report, lexer.Lexes [65] initial.cursor tokens final.cursor ∧
      SourceLoop.Sequence machine hooks.handler 2 2 0 () (tokens.map tokenCall)
        initial.parsed.1 initial.parsed.2 report ∧
      report.summary.halt = .accepted ∧ report.summary.world = 1 := by
  obtain ⟨l, p, _, run, hSource, hParser, _⟩ :=
    success.refines (sourceRefines [65]) parserRefines (frames [65])
      ⟨rfl, by decide, by decide⟩ ⟨rfl, Or.inl rfl⟩ rfl
  obtain ⟨tokens, lexes, accepts⟩ := run.accepted
  obtain ⟨report, seq, halt, _, world, _⟩ := acceptedSequence accepts
  exact ⟨tokens, report, hSource.1 ▸ lexes, seq, halt, world.trans (congrArg Prod.snd hParser.1)⟩

example : a.original [65] = [65] := rfl

example :
    Runs (port.admitNext (next [33, 65, 65])) (port.admitPush parser) initial rejectedRun (.syntax ()) rejected ∧
      rejected.cursor.unused [33, 65, 65] = [65, 65] ∧ port.ready rejected := by
  obtain ⟨_, _, admitted, _, _, _, ready⟩ :=
    earlyStop.refines (sourceRefines [33, 65, 65]) parserRefines (frames [33, 65, 65])
      ⟨rfl, by decide, by decide⟩ ⟨rfl, Or.inl rfl⟩ rfl
  exact ⟨admitted, rfl, ready⟩

example : ∃ trace result after, Runs (port.admitNext (next [65]))
    (port.admitPush parser) initial trace result after :=
  Runs.finite (sourceRefines [65]) parserRefines (frames [65])
    ⟨rfl, by decide, by decide⟩ ⟨rfl, Or.inl rfl⟩ rfl

example : pushResult (runPush machine hooks 2 0 (.token true 0) () (.init ()) 0).halt = none := rfl

end Silmaril.Formats.Lemon.Runtime.TokenSource.Tests
