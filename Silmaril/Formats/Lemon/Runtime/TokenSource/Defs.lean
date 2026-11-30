module

public import Silmaril.Semantics.Tokens.Driver.Defs
public import Silmaril.Formats.Lemon.Runtime.SourceLoop.Sequence.Defs

/-! The explicit-EOF driver can use Lemon's existing source-loop pushes. -/

@[expose] public section
namespace Silmaril.Formats.Lemon.Runtime.TokenSource

open Silmaril.Tokens.Driver (Located PushResult)

variable {C A K S R T V W O Tok : Type}

def encode (tokenCall : Located Tok → TokenCall S T A) (eof : T) (eofExtra : A) :
    Option (Located Tok) → Input S T × A
  | none => (.eof eof, eofExtra)
  | some token => ((tokenCall token).input, (tokenCall token).extra)

/-- The four completed template outcomes. Interpreter budget and unsupported
configurations have no matching return. Hook effects stay in the world and events. -/
def pushResult : Halt → Option (PushResult Unit Unit)
  | .shifted => some .shifted
  | .accepted => some .accepted
  | .rejected => some (.syntax ())
  | .overflow => some (.resource ())
  | .exhausted | .invalid => none

/-- This adapter only changes the input and return interface. Stack lifecycle,
hook semantics, and the bounded source-loop witness are exactly Lemon's. -/
def push (machine : Machine K S R T V) (handler : Handler C A K S R T V W O)
    (capacity fuel : Nat) (tokenCall : Located Tok → TokenCall S T A) (eof : T) (eofExtra : A) :
    Silmaril.Tokens.Driver.Push (Parser C A K S V × W) Tok Unit Unit (Event S R O) :=
  fun input before reply after events =>
    let args := encode tokenCall eof eofExtra input
    ∃ halt, pushResult halt = some reply ∧
      SourceLoop.BoundedPush machine handler capacity fuel args.1 args.2 before.1 before.2
        ⟨halt, after.1, after.2, events⟩

end Silmaril.Formats.Lemon.Runtime.TokenSource
