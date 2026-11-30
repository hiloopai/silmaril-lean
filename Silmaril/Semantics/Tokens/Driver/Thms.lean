module

public import Silmaril.Semantics.Tokens.Driver.Defs
import Silmaril.Proofs.Semantics.Tokens.Driver.Composition

namespace Silmaril.Tokens.Driver

variable {α L T E F R C P SO PO : Type}
variable {lexer : Tokenizer α L T E} {input : List α} {port : Port C T}
variable {next : Next C T E R SO} {push : Push C T F R PO} {spec : Push P T F R PO}
variable {observes : SourceObserves L T E R SO}
variable {source : Cursor L → C → Prop} {parser : P → C → Prop}

/-- Every finite run of the call protocol from represented, ready state uses
only admitted calls and refines the independent source and parser semantics.
The terminal state represents both components and has no outstanding grant. -/
public theorem Runs.refines
    (lex : SourceRefines lexer input port next source observes)
    (parse : ParserRefines port push spec parser)
    (frame : Frames port next push source parser) {before trace result after l p}
    (run : Runs next push before trace result after)
    (hs : source l before) (hp : parser p before) (ready : port.ready before) :
    ∃ l' p', Runs (port.admitNext next) (port.admitPush push) before trace result after ∧
      Runs (lexer.liftNext input observes) (liftPush spec) (l, p) trace result (l', p') ∧
      source l' after ∧ parser p' after ∧ port.ready after :=
  Proofs.refines lex parse frame run hs hp ready

/-- Local totality and decreasing source rank give a finite admitted execution.
The theorem allows different results for different legal provider choices. -/
public theorem Runs.finite
    (lex : SourceRefines lexer input port next source observes)
    (parse : ParserRefines port push spec parser)
    (frame : Frames port next push source parser) {l p before}
    (hs : source l before) (hp : parser p before) (ready : port.ready before) :
    ∃ trace result after, Runs (port.admitNext next) (port.admitPush push) before trace result after :=
  Proofs.finite lex parse frame hs hp ready

/-- Whole-input acceptance supplies a successful independent tokenization and
acceptance of those same tokens by the parser, with its exact observation batches. -/
public theorem Runs.accepted {before after : Cursor L × P} {trace}
    (run : Runs (lexer.liftNext input observes) (liftPush spec) before trace .accepted after) :
    ∃ tokens, lexer.Lexes input before.1 tokens after.1 ∧ Accepts spec before.2 tokens after.2
      (trace.filterMap fun | .push _ _ events => some events | .pull .. => none) :=
  Proofs.accepted run rfl

public theorem Tokenizer.Lexes.atEnd {before tokens after}
    (lexes : lexer.Lexes input before tokens after) : after.committed = input.length := by
  induction lexes with
  | «end» step => exact step.2.2
  | pending _ _ ih | token _ _ ih => exact ih

end Silmaril.Tokens.Driver
