module

public import Silmaril.Semantics.Tokens.Driver.Defs

namespace Silmaril.Tokens.Driver.Proofs

variable {α L T E F R C P SO PO : Type}
variable {lexer : Tokenizer α L T E} {input : List α} {port : Port C T}
variable {next : Next C T E R SO} {push : Push C T F R PO} {spec : Push P T F R PO}
variable {observes : SourceObserves L T E R SO}
variable {source : Cursor L → C → Prop} {parser : P → C → Prop}

private theorem pullStep (lex : SourceRefines lexer input port next source observes)
    (frame : Frames port next push source parser)
    {l p before reply after events}
    (hs : source l before) (hp : parser p before) (pull : port.admitNext next before reply after events) :
    ∃ l', lexer.liftNext (P := P) (SO := SO) input observes (l, p) reply (l', p) events ∧
      source l' after ∧ parser p after ∧ port.afterPull reply after := by
  obtain ⟨l', step, observed, represents, handoff⟩ := lex.returns hs pull.1 pull.2
  exact ⟨l', ⟨step, rfl, observed⟩, represents, frame.pull hp pull, handoff⟩

private theorem pushStep (parse : ParserRefines port push spec parser)
    (frame : Frames port next push source parser)
    {l p before token reply after events}
    (hs : source l before) (hp : parser p before)
    (call : port.admitPush push token before reply after events) :
    ∃ p', liftPush spec token (l, p) reply (l, p') events ∧
      source l after ∧ parser p' after ∧ port.ready after := by
  obtain ⟨p', step, represents, ready⟩ := parse.returns hp call.1 call.2
  exact ⟨p', ⟨step, rfl⟩, frame.push hs call, represents, ready⟩

public theorem refines
    (lex : SourceRefines lexer input port next source observes)
    (parse : ParserRefines port push spec parser)
    (frame : Frames port next push source parser) {before trace result after l p}
    (run : Runs next push before trace result after)
    (hs : source l before) (hp : parser p before) (ready : port.ready before) :
    ∃ l' p', Runs (port.admitNext next) (port.admitPush push) before trace result after ∧
      Runs (lexer.liftNext input observes) (liftPush spec) (l, p) trace result (l', p') ∧
      source l' after ∧ parser p' after ∧ port.ready after := by
  induction run generalizing l p with
  | lexical pull =>
    obtain ⟨l', step, hs', hp', ready'⟩ := pullStep lex frame hs hp ⟨ready, pull⟩
    exact ⟨l', p, .lexical ⟨ready, pull⟩, .lexical step, hs', hp', ready'⟩
  | resource pull =>
    obtain ⟨l', step, hs', hp', ready'⟩ := pullStep lex frame hs hp ⟨ready, pull⟩
    exact ⟨l', p, .resource ⟨ready, pull⟩, .resource step, hs', hp', ready'⟩
  | pending pull _ ih =>
    obtain ⟨middle, step, hsm, hpm, ready'⟩ := pullStep lex frame hs hp ⟨ready, pull⟩
    obtain ⟨l', p', admitted, rest, hs', hp', ready''⟩ := ih hsm hpm ready'
    exact ⟨l', p', .pending ⟨ready, pull⟩ admitted, .pending step rest, hs', hp', ready''⟩
  | eof pull call stops =>
    obtain ⟨l', step, hsm, hpm, offer⟩ := pullStep lex frame hs hp ⟨ready, pull⟩
    obtain ⟨p', pushed, hs', hp', ready'⟩ := pushStep parse frame hsm hpm ⟨offer, call⟩
    exact ⟨l', p', .eof ⟨ready, pull⟩ ⟨offer, call⟩ stops, .eof step pushed stops, hs', hp', ready'⟩
  | stop pull call stops =>
    obtain ⟨l', step, hsm, hpm, offer⟩ := pullStep lex frame hs hp ⟨ready, pull⟩
    obtain ⟨p', pushed, hs', hp', ready'⟩ := pushStep parse frame hsm hpm ⟨offer, call⟩
    exact ⟨l', p', .stop ⟨ready, pull⟩ ⟨offer, call⟩ stops, .stop step pushed stops, hs', hp', ready'⟩
  | shift pull call _ ih =>
    obtain ⟨middle, step, hsm, hpm, offer⟩ := pullStep lex frame hs hp ⟨ready, pull⟩
    obtain ⟨_, pushed, hsr, hpr, ready'⟩ := pushStep parse frame hsm hpm ⟨offer, call⟩
    obtain ⟨l', p', admitted, rest, hs', hp', ready''⟩ := ih hsr hpr ready'
    exact ⟨l', p', .shift ⟨ready, pull⟩ ⟨offer, call⟩ admitted, .shift step pushed rest, hs', hp', ready''⟩

private theorem eofStops (reply : PushResult F R) :
    ∃ result : Stop E F R, disposition (none : Option (Located T)) reply = some result := by
  cases reply <;> exact ⟨_, rfl⟩

private theorem tokenStops (token : Located T) (reply : PushResult F R) :
    reply = .shifted ∨ ∃ result : Stop E F R, disposition (some token) reply = some result := by
  cases reply
  · exact .inl rfl
  all_goals exact .inr ⟨_, rfl⟩

public theorem finite
    (lex : SourceRefines lexer input port next source observes) (parse : ParserRefines port push spec parser)
    (frame : Frames port next push source parser) {l p before}
    (hs : source l before) (hp : parser p before) (ready : port.ready before) :
    ∃ trace result after, Runs (port.admitNext next) (port.admitPush push) before trace result after := by
  have fromRank (n : Nat) : ∀ {l p before}, lexer.rank input l = n →
      source l before → parser p before → port.ready before →
      ∃ trace result after, Runs (port.admitNext next) (port.admitPush push) before trace result after := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro l p before rank hs hp ready
      obtain ⟨reply, middle, reads, pulled⟩ := lex.total hs ready
      have pull := And.intro ready pulled
      obtain ⟨l', step, hs', hp', handoff⟩ := pullStep lex frame hs hp pull
      cases reply with
      | resource cause => exact ⟨_, _, _, .resource pull⟩
      | lex reply =>
        cases reply with
        | error cause => exact ⟨_, _, _, .lexical pull⟩
        | «end» =>
          obtain ⟨reply, after, events, pushed⟩ := parse.total hp' handoff
          obtain ⟨result, stops⟩ := eofStops (E := E) (T := T) reply
          exact ⟨_, result, after, .eof pull ⟨handoff, pushed⟩ stops⟩
        | pending =>
          have lt : lexer.rank input l' < n := rank ▸ step.1.2.2
          obtain ⟨trace, result, after, rest⟩ := ih _ lt rfl hs' hp' handoff
          exact ⟨_, result, after, .pending pull rest⟩
        | token token =>
          obtain ⟨reply, after, events, pushed⟩ := parse.total hp' handoff
          have call := And.intro handoff pushed
          rcases tokenStops (E := E) token reply with rfl | ⟨result, stops⟩
          · have lt : lexer.rank input l' < n := rank ▸ step.1.2.2.2.2.2
            obtain ⟨_, _, hsr, hpr, ready'⟩ := pushStep parse frame hs' hp' call
            obtain ⟨trace, result, final, rest⟩ := ih _ lt rfl hsr hpr ready'
            exact ⟨_, result, final, .shift pull call rest⟩
          · exact ⟨_, result, after, .stop pull call stops⟩
  exact fromRank _ rfl hs hp ready

public theorem accepted {before after : Cursor L × P} {trace result}
    (run : Runs (lexer.liftNext (SO := SO) input observes) (liftPush spec) before trace result after)
    (accepts : result = (.accepted : Stop E F R)) :
    ∃ tokens, lexer.Lexes input before.1 tokens after.1 ∧ Accepts spec before.2 tokens after.2
      (trace.filterMap fun | .push _ _ events => some events | .pull .. => none) := by
  induction run with
  | lexical => cases accepts
  | resource => cases accepts
  | pending pull _ ih =>
    obtain ⟨tokens, lexes, parses⟩ := ih accepts
    rw [pull.2.1] at parses
    exact ⟨tokens, .pending pull.1 lexes, parses⟩
  | eof pull call stops =>
    rw [accepts] at stops
    cases ‹PushResult F R› <;> simp [disposition] at stops
    rw [call.2]
    exact ⟨[], .end pull.1, .eof (pull.2.1 ▸ call.1)⟩
  | stop _ _ stops =>
    rw [accepts] at stops
    cases ‹PushResult F R› <;> simp [disposition] at stops
  | shift pull call _ ih =>
    obtain ⟨tokens, lexes, parses⟩ := ih accepts
    rw [call.2] at lexes
    exact ⟨_ :: tokens, .token pull.1 lexes, .token (pull.2.1 ▸ call.1) parses⟩

end Silmaril.Tokens.Driver.Proofs
