module

import Silmaril.Machine.Lemon.Pipeline.Lir.Thms
import Silmaril.Semantics.Tokens.Driver.Thms

namespace Silmaril.Machine.Lemon.Pipeline.IR.Checks

open Silmaril.Machine.Lir
open Silmaril.Tokens.Driver
open Silmaril.Formats.Lemon

private inductive Phase
  | initial | resume | token | endReady | eof | done
  deriving DecidableEq

private def token : Located Unit := ⟨(), 0, 1⟩
private def bytes : List Nat := [65]

private def cursor : Phase → Cursor Bool
  | .initial => ⟨true, 0, 0⟩
  | .resume => ⟨false, 0, 0⟩
  | _ => ⟨false, 1, 1⟩

private def shifted : Phase → Bool
  | .endReady | .eof | .done => true
  | _ => false

private def grant : Phase → Option (Option (Located Unit))
  | .token => some (some token)
  | .eof => some none
  | _ => none

private def port : Port Phase Unit where
  ready phase := grant phase = none
  offered input phase := grant phase = some input
  exclusive ready offer := by rw [ready] at offer; cases offer
  unique first second := Option.some.inj (first.symm.trans second)

private def lexer : Tokenizer Nat Bool Unit Unit where
  rank input c := input.length - c.committed + if c.lexer then 1 else 0
  step input c reply d :=
    match reply with
    | .pending => c = cursor .initial ∧ d = cursor .resume
    | .token t => t = token ∧ input[c.committed]? = some 65 ∧ c = cursor .resume ∧ d = cursor .token
    | .end => c = d
    | .error _ => False

private def parse : Push Bool Unit Unit Unit Nat
  | some t, before, reply, after, events =>
    t = token ∧ before = false ∧ reply = .shifted ∧ after = true ∧ events = [7]
  | none, before, reply, after, events =>
    before = true ∧ reply = .accepted ∧ after = true ∧ events = [8]

private def model : Model Nat Bool Unit Unit Unit Unit Phase Bool Nat Nat where
  lexer := lexer
  input := bytes
  port := port
  source l phase := l = cursor phase
  parser p phase := p = shifted phase
  reads l _ l' events := events = (bytes.drop l.inspected).take (l'.inspected - l.inspected)
  parse := parse

private def nextBody : Func Unit :=
  ⟨[.reg ()], 0, [⟨[.op (.load .b1 .zero () () 0)], .ret [.reg ()]⟩]⟩

private def echo : Func Unit := ⟨[.reg ()], 0, [⟨[], .ret [.reg ()]⟩]⟩
private def pushBody : Func Unit :=
  ⟨[.reg ()], 0, [⟨[.call 2 [.reg ()] [.reg ()]], .ret [.reg ()]⟩]⟩
private def bag : Bag Export Unit :=
  ⟨[(0, nextBody), (1, pushBody)], fun | .next => some 0 | .push => some 1⟩
private def link : Installation Unit := ⟨⟨[nextBody, pushBody, echo]⟩, fun f => [f]⟩
private def memory : Memory := .ofList 3 [0, 65, 2]
private def watch (f : FuncId) : Option Unit := if f = 2 then some () else none

private abbrev ActionSig := Runtime.Actions.signature Unit Word Unit Unit Unit Unit Unit
private abbrev Typed := Runtime.Actions.Receipt Unit Word Unit Unit Unit Unit Unit Unit Nat

private def actionWord : ActionSig.Request → Word
  | .accept _ word => word
  | _ => 0

private def actions : Runtime.Actions.Contract Unit Word Unit Unit Unit Unit Unit Unit Nat where
  admits _ _ := True
  post q _ _ _ events := events = [(actionWord q).toNat]

private def provider : IR.Provider ActionSig Unit Unit (fun _ => Nat) where
  target _ := 2
  hook _ := ()
  args q := [actionWord q]
  reply q _ values := values = [actionWord q]
  world mem _ := mem = memory
  observes _ raw events := events = [(raw.args.head?.getD 0).toNat]

private def typed (word : Word) : Typed :=
  ⟨.accept () word, (), (), (), [word.toNat]⟩

private def rawCall (word : Word) : Lir.Receipt Unit :=
  ⟨(), 2, [word], [word], memory, memory⟩

private def nextWord : Phase → Word
  | .initial => 0
  | .resume => 1
  | _ => 2

private def sourceWord : Phase → Word
  | .resume => 65
  | phase => nextWord phase

private def pushWord (input : Option (Located Unit)) : Word :=
  if input.isSome then 7 else 8

private def args : Request Unit → Phase → List Word
  | .next, before => [nextWord before]
  | .push input, _ => [pushWord input]

private def resultWords : Request Unit → Phase → List Word
  | .next, before => [sourceWord before]
  | .push input, _ => [pushWord input]

private def decode (q : Request Unit) (before : Phase) (raw : IR.Return Unit) :
    Option (Outcome Unit Unit Unit Unit Phase Nat Nat Typed q) :=
  if raw.values = resultWords q before then
    match q with
    | .next =>
      some (match before with
        | .initial => ⟨.lex .pending, .resume, [], []⟩
        | .resume => ⟨.lex (.token token), .token, [(65 : Nat)], []⟩
        | _ => ⟨.lex .end, .eof, [], []⟩)
    | .push input =>
      some (if input.isSome then ⟨.shifted, .endReady, [(7 : Nat)], [typed 7]⟩
        else ⟨.accepted, .done, [(8 : Nat)], [typed 8]⟩)
  else none

private def api : Interface Unit Unit Unit Unit Phase Nat Nat Unit Unit Unit ActionSig (fun _ => Nat) where
  bag := bag
  link := link
  memory _ := memory
  args := args
  watch _ _ := watch
  provider := provider
  decode := decode
  observes
    | .next, _, raw, _, events =>
      events = if raw.values = [65] then [(65 : Nat)] else []
    | .push _, _, _, receipts, events => events = receipts.flatMap (·.events)

private def start (f : FuncId) (word : Word) : State Unit :=
  ⟨⟨f, 0, 0⟩, Frame.empty.set () word, [], memory⟩

private def entered (word : Word) : State Unit :=
  { start 2 word with stack := [⟨(start 1 word).point, (start 1 word).frame⟩] }

private def resumed (word : Word) : State Unit :=
  { start 1 word with point := ⟨1, 0, 1⟩ }

private theorem ownsNext : bag.Owns 0 := ⟨nextBody, by decide⟩
private theorem ownsPush : bag.Owns 1 := ⟨pushBody, by decide⟩
private theorem noProvider : ¬ bag.Owns 2 := by simp [Bag.Owns, bag]

private def loaded (phase : Phase) : State Unit :=
  { start 0 (sourceWord phase) with point := ⟨0, 0, 1⟩ }

private theorem sourceStep (phase : Phase) :
    Lir.step link.program (start 0 (nextWord phase)) = .running (loaded phase) := by
  cases phase <;> rfl

private theorem sourceRuns (phase : Phase) :
    bag.Run link watch (start 0 (nextWord phase)) [] [sourceWord phase] memory :=
  .next ownsNext (sourceStep phase) ownsNext (.ret ownsNext rfl)

private theorem parserRuns (word : Word) :
    bag.Run link watch (start 1 word) [rawCall word] [word] memory := by
  exact .invoke (entry := entered word) (last := entered word) (resume := resumed word)
    ownsPush rfl rfl rfl rfl rfl .refl rfl rfl rfl ⟨rfl, rfl, rfl⟩ (.ret ownsPush rfl)

private theorem returnUnique {s : State Unit} {word calls values final}
    (step : Lir.step link.program s = .returned [word] memory)
    (run : bag.Run link watch s calls values final) :
    calls = [] ∧ values = [word] ∧ final = memory := by
  cases run with
  | ret _ result =>
    cases step.symm.trans result
    exact ⟨rfl, rfl, rfl⟩
  | next _ running _ _ => simp [Lir.Step, step] at running
  | invoke _ _ _ _ running _ _ _ _ _ _ _ => simp [Lir.Step, step] at running

private theorem sourceUnique {phase calls values final}
    (run : bag.Run link watch (start 0 (nextWord phase)) calls values final) :
    calls = [] ∧ values = [sourceWord phase] ∧ final = memory := by
  cases run with
  | ret _ result => rw [sourceStep] at result; cases result
  | next _ step _ rest =>
    have eq := Lir.Result.running.inj ((sourceStep phase).symm.trans step)
    subst eq
    exact returnUnique (s := loaded phase) rfl rest
  | invoke _ _ site _ _ _ _ _ _ _ _ _ =>
    have fetched : link.program.fetch (start 0 (nextWord phase)).point =
        some (.instr (.op (.load .b1 .zero () () 0))) := rfl
    rw [fetched] at site
    cases site

private theorem parserUnique {word calls values final}
    (run : bag.Run link watch (start 1 word) calls values final) :
    calls = [rawCall word] ∧ values = [word] ∧ final = memory := by
  have callStep : Lir.step link.program (start 1 word) = .running (entered word) := rfl
  have retStep : Lir.step link.program (entered word) = .running (resumed word) := rfl
  cases run with
  | ret _ h => rw [callStep] at h; cases h
  | next _ running owns _ =>
    have eq := Lir.Result.running.inj (callStep.symm.trans running)
    subst eq
    exact (noProvider owns).elim
  | @invoke _ entry last resume f hook source results vals locs outs tail _ _
      _ watched site inputs enters _ body exitSite outputs returns _ rest =>
    have fetch : link.program.fetch (start 1 word).point =
        some (.instr (.call 2 [.reg ()] [.reg ()])) := rfl
    rw [fetch] at site
    cases site
    have eq := Lir.Result.running.inj (callStep.symm.trans enters)
    subst entry
    obtain same | ⟨middle, ⟨_, inside, _, stepping⟩, _⟩ := body.cases_head
    · subst last
      have eq := Lir.Result.running.inj (retStep.symm.trans returns)
      subst resume
      have hookEq : some () = some hook := watched
      cases hookEq
      have argEq : some [word] = some vals := inputs
      cases argEq
      have exitFetch : link.program.fetch (entered word).point = some (.term (.ret [.reg ()])) := rfl
      rw [exitFetch] at exitSite
      cases exitSite
      have resultEq : some [word] = some outs := outputs
      cases resultEq
      obtain ⟨rfl, rfl, rfl⟩ := returnUnique (word := word) (s := resumed word) rfl rest
      exact ⟨rfl, rfl, rfl⟩
    · have eq := Lir.Result.running.inj (retStep.symm.trans stepping)
      subst middle
      simp [link, resumed, start] at inside

private def expected (q : Request Unit) (phase : Phase) : IR.Return Unit :=
  match q with
  | .next => ⟨[], [sourceWord phase], memory⟩
  | .push input => ⟨[rawCall (pushWord input)], [pushWord input], memory⟩

private theorem expectedRuns (q : Request Unit) (before : Phase) :
    api.Returns q before (expected q before) := by
  cases q with
  | next => exact ⟨0, start 0 (nextWord before), rfl, rfl, sourceRuns before⟩
  | push input => exact ⟨1, start 1 (pushWord input), rfl, rfl, parserRuns _⟩

private theorem uniqueReturn {q before raw} (run : api.Returns q before raw) :
    raw = expected q before := by
  obtain ⟨f, state, entry, starts, executes⟩ := run
  cases raw with
  | mk calls values final =>
    cases q with
    | next =>
      have fEq : some 0 = some f := entry
      cases fEq
      have stateEq : some (start 0 (nextWord before)) = some state := starts
      cases stateEq
      obtain ⟨rfl, rfl, rfl⟩ := sourceUnique executes
      rfl
    | push input =>
      have fEq : some 1 = some f := entry
      cases fEq
      have stateEq : some (start 1 (pushWord input)) = some state := starts
      cases stateEq
      obtain ⟨rfl, rfl, rfl⟩ := parserUnique executes
      rfl

private theorem matchAction (word : Word) : provider.Matches (rawCall word) (typed word) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem decodesExpected (q : Request Unit) (phase : Phase) :
    ∃ out, api.Decodes q phase (expected q phase) out := by
  cases q with
  | next => cases phase <;> exact ⟨_, rfl, rfl, .nil, rfl⟩
  | push input =>
    cases input
    · exact ⟨_, rfl, rfl, .cons (matchAction 8) .nil, rfl⟩
    · exact ⟨_, rfl, rfl, .cons (matchAction 7) .nil, rfl⟩

private theorem valid : api.Valid model actions where
  installed := by
    refine ⟨by decide, ?_, ?_⟩
    · intro f body member
      change (f, body) ∈ [(0, nextBody), (1, pushBody)] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with h | h <;> cases h <;> rfl
    · intro method f entry
      cases method
      · have eq : some 0 = some f := entry
        cases eq
        exact ownsNext
      · have eq : some 1 = some f := entry
        cases eq
        exact ownsPush
  imports := by
    intro _ _ f hook watched
    have fEq : f = 2 := by
      by_contra neq
      simp [api, watch, neq] at watched
    subst f
    refine ⟨List.mem_cons_self, ?_⟩
    intro g member
    have : g = 2 := by simpa [api, link] using member
    subst g
    exact ⟨noProvider, rfl, fun _ => rfl⟩
  progress q phase _ := ⟨expected q phase, expectedRuns q phase⟩
  decode q phase raw _ run := by
    rw [uniqueReturn run]
    exact decodesExpected q phase
  providers := by
    intro _ _ _ _ _ concrete _ receipt matched
    obtain ⟨_, _, argEq, _, _, _, events⟩ := matched
    change concrete.args = [actionWord receipt.request] at argEq
    refine ⟨trivial, ?_⟩
    change receipt.events = [(actionWord receipt.request).toNat]
    change receipt.events = [(concrete.args.head?.getD 0).toNat] at events
    simpa only [argEq, List.head?_cons, Option.getD_some] using events
  body := by
    intro q before raw out admitted run decoded _
    rw [uniqueReturn run] at decoded
    have result := decoded.1
    cases q with
    | next =>
      cases before <;> simp [Model.admits, model, port, grant] at admitted
      all_goals
        cases result
        simp [Model.post, model, Port.afterPull, port, grant, cursor, shifted, lexer,
          Tokenizer.Allows, Tokenizer.ValidStep, Cursor.Advances, bytes, token]
        rfl
    | push input =>
      cases before <;> simp [Model.admits, model, port, grant] at admitted
      · subst input
        cases result
        simp [Model.post, model, port, grant, shifted, parse, cursor]
        rfl
      · subst input
        cases result
        simp [Model.post, model, port, grant, shifted, parse, cursor]
        rfl

private def trace : List (Event Unit Unit Unit Unit Nat Nat) :=
  [.pull (.lex .pending) [], .pull (.lex (.token token)) [65], .push (some token) .shifted [7],
    .pull (.lex .end) [], .push none .accepted [8]]

private theorem run : Runs api.runner.next api.runner.push .initial trace .accepted .done := by
  refine .pending (middle := .resume) ?_
    (.shift (middle := .token) (resume := .endReady) ?_ ?_ (.eof (middle := .eof) ?_ ?_ rfl))
  · exact ⟨[], _, expectedRuns .next .initial, rfl, rfl, .nil, rfl⟩
  · exact ⟨[], _, expectedRuns .next .resume, rfl, rfl, .nil, rfl⟩
  · exact ⟨[typed 7], _, expectedRuns (.push (some token)) .token, rfl, rfl, .cons (matchAction 7) .nil, rfl⟩
  · exact ⟨[], _, expectedRuns .next .endReady, rfl, rfl, .nil, rfl⟩
  · exact ⟨[typed 8], _, expectedRuns (.push none) .eof, rfl, rfl, .cons (matchAction 8) .nil, rfl⟩

/-- The actual provider executes on both pushes. The client observes the pending
pull, one byte, a shift and the accepted EOF in their original order. -/
example : ∃ tokens, lexer.Lexes bytes (cursor .initial) tokens (cursor .done) ∧
    Accepts parse false tokens true [[7], [8]] ∧ model.port.ready .done := by
  obtain ⟨l, p, _, abstract, finalSource, finalParser, ready⟩ :=
    valid.client.returns (l := cursor .initial) (p := false) rfl rfl rfl run
  have lEq : l = cursor .done := finalSource
  have pEq : p = true := finalParser
  subst l
  subst p
  obtain ⟨tokens, lexes, accepts⟩ := abstract.accepted
  exact ⟨tokens, lexes, accepts, ready⟩

example : ∃ trace result after,
    Runs (port.admitNext api.runner.next) (port.admitPush api.runner.push) .initial trace result after :=
  valid.client.progress (l := cursor .initial) (p := false) rfl rfl rfl

/-- The same watched hook and target cannot justify a different request. -/
example : ¬ provider.Matches (rawCall 7) (typed 8) := by
  intro matched
  have unequal : ([7] : List Word) ≠ [8] := by decide
  exact unequal matched.2.2.1

end Silmaril.Machine.Lemon.Pipeline.IR.Checks
