module

public import Silmaril.Formats.Cbor.Events.Definite.Defs
public import Silmaril.Formats.Cbor.Sax.Token.Defs
public import Silmaril.Formats.Parser.Event.Incremental.Defs

/-!
# Incremental SAX reader for one definite CBOR item with shortest heads

A byte advances the tokenizer. A completed token advances the event stack and
emits the token followed by all newly due synthetic ends. No tree is built.
The machine preserves output on failure. Only a successful EOF accepts it.
-/

@[expose] public section

namespace Silmaril.Formats.Cbor.Sax

open Events.Definite (Stack)

/-- Pop every end now due, innermost first. Ends of definite containers
occupy no input bytes. -/
def drain : Stack → Stack × List Event
  | .endArray n s => let r := drain s; (r.1, .endArray (some n) :: r.2)
  | .endMap n s => let r := drain s; (r.1, .endMap (some n) :: r.2)
  | s => (s, [])

/-- The state retains no previously emitted events. -/
structure State where
  stack : Stack
  scanner : Token.State
  deriving DecidableEq, Repr

def initial : State := ⟨Events.Definite.initial, .start⟩

inductive Error where
  /-- Malformed token or unsupported head, including indefinite and overlong forms. -/
  | invalidToken
  /-- A byte after one complete root. -/
  | trailingData
  /-- EOF before one complete root. -/
  | unexpectedEof
  deriving DecidableEq, Repr

/-- Deliver one completed token. The stack checks its bounds and arity. -/
def commit (s : Stack) (e : Event) : Except Error State × List Event :=
  match Events.Definite.step s e with
  | none => (.error .invalidToken, [])
  | some t =>
    let r := drain t
    (.ok ⟨r.1, .start⟩, e :: r.2)

/-- The last byte of a token emits it immediately, even inside an open container. -/
def step (s : State) (b : UInt8) : Except Error State × List Event :=
  if s.stack = .done then (.error .trailingData, [])
  else
    match Token.step s.scanner b with
    | none => (.error .invalidToken, [])
    | some (.more p) => (.ok ⟨s.stack, p⟩, [])
    | some (.token e) => commit s.stack e

/-- EOF cannot synthesize a missing token or close an unfinished container. -/
def finish (s : State) : Except Error Unit × List Event :=
  if s = ⟨.done, .start⟩ then (.ok (), []) else (.error .unexpectedEof, [])

def machine : Parser.Event.Machine State UInt8 Event Error := ⟨initial, step, finish⟩

/-- Whole-input projection. Use `machine.run` to observe the error and emitted prefix. -/
def parse (w : List UInt8) : Option (List Event) := machine.parse? w

end Silmaril.Formats.Cbor.Sax

end
