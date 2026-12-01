module

public import Silmaril.Machine.Lemon.Pipeline.Defs
import Silmaril.Semantics.Tokens.Driver.Thms

namespace Silmaril.Machine.Lemon.Pipeline.Proofs

open Silmaril.Tokens.Driver
open Silmaril.Semantics.FunctionBag

variable {α L T E F R C P SO PO Call : Type}
variable {model : Model α L T E F R C P SO PO}
variable {runner : BagRunner C T E F R SO PO Call}

public theorem client (correct : runner.Satisfies model.contract) : model.Client runner := by
  have source : SourceRefines model.lexer model.input model.port runner.next model.source model.reads := by
    constructor
    · rintro l before reply after events represented ready ⟨calls, run⟩
      obtain ⟨handoff, returns, _⟩ := correct.sound (q := .next) ready run
      obtain ⟨l', allows, reads, final⟩ := returns l represented
      exact ⟨l', allows, reads, final, handoff⟩
    · intro l before _ ready
      exact correct.total (q := .next) ready
  have parser : ParserRefines model.port runner.push model.parse model.parser := by
    constructor
    · rintro p token before reply after events represented offered ⟨calls, run⟩
      obtain ⟨ready, returns, _⟩ := correct.sound (q := .push token) offered run
      obtain ⟨p', parses, final⟩ := returns p represented
      exact ⟨p', parses, final, ready⟩
    · intro p token before _ offered
      exact correct.total (q := .push token) offered
  have frames : Frames model.port runner.next runner.push model.source model.parser := by
    constructor
    · rintro p before reply after events represented ⟨ready, calls, run⟩
      exact (correct.sound (q := .next) ready run).2.2 p represented
    · rintro l token before reply after events represented ⟨offered, calls, run⟩
      exact (correct.sound (q := .push token) offered run).2.2 l represented
  exact ⟨Runs.finite source parser frames, fun hs hp ready run =>
    Runs.refines source parser frames run hs hp ready⟩

end Silmaril.Machine.Lemon.Pipeline.Proofs
