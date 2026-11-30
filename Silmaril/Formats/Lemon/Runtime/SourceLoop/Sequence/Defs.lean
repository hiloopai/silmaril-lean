module
public import Silmaril.Formats.Lemon.Runtime.Execution.Sequence.Defs
public import Silmaril.Formats.Lemon.Runtime.SourceLoop.Defs

@[expose] public section
namespace Silmaril.Formats.Lemon.Runtime.SourceLoop

variable {C A K S R T V W O : Type}

abbrev BoundedPush (machine : Machine K S R T V) (handler : Handler C A K S R T V W O)
    (capacity fuel : Nat) (input : Input S T) (extra : A) (parser : Parser C A K S V) (world : W)
    (report : PushReport C A K S R V W O) : Prop :=
  ∃ count ≤ fuel, Push machine handler capacity input extra parser world count report

/-- Source returns for the calls made by the complete-stream driver. The
driver advances only after a shift and supplies EOF after the final token. -/
inductive Sequence (machine : Machine K S R T V) (handler : Handler C A K S R T V W O)
    (capacity fuel : Nat) (eof : T) (eofExtra : A) :
    List (TokenCall S T A) → Parser C A K S V → W → CompleteReport C A K S R V W O → Prop
  | eof {parser world report}
      (call : BoundedPush machine handler capacity fuel (.eof eof) eofExtra parser world report) :
      Sequence machine handler capacity fuel eof eofExtra [] parser world (.eof report)
  | stop {token tokens parser world report}
      (call : BoundedPush machine handler capacity fuel token.input token.extra parser world report)
      (stop : report.halt ≠ .shifted) :
      Sequence machine handler capacity fuel eof eofExtra (token :: tokens) parser world (.stop report)
  | shift {token tokens parser world head tail}
      (call : BoundedPush machine handler capacity fuel token.input token.extra parser world head)
      (shifted : head.halt = .shifted)
      (rest : Sequence machine handler capacity fuel eof eofExtra tokens head.state head.world tail) :
      Sequence machine handler capacity fuel eof eofExtra (token :: tokens) parser world (.shift head tail)

end Silmaril.Formats.Lemon.Runtime.SourceLoop
