module

/-!
# Finite incremental readers with observable output and errors

Use distinct input and output alphabets at each stage. A lexer can read
bytes and commit tokens, a parser can read tokens and commit structural
events. Neither needs to build an AST. The machine determines its framing
policy, error type and any resource limits.
-/

@[expose] public section

namespace Silmaril.Formats.Parser.Event

universe u v w x

/-- Output is committed in order, including output returned alongside an
error. The error replaces the state. EOF can emit and can fail. -/
structure Machine (S : Type u) (I : Type v) (O : Type w) (Err : Type x) where
  init : S
  step : S → I → Except Err S × List O
  finish : S → Except Err Unit × List O

namespace Machine

variable {S : Type u} {I : Type v} {O : Type w} {Err : Type x} (m : Machine S I O Err)

/-- Read a chunk. Stop on the first error. Chunk boundaries never signal EOF. -/
def feed : Except Err S → List I → Except Err S × List O
  | .error e, _ => (.error e, [])
  | .ok s, [] => (.ok s, [])
  | .ok s, i :: is =>
    let head := m.step s i
    let tail := feed head.1 is
    (tail.1, head.2 ++ tail.2)

/-- Thread states through chunks and collect the output in delivery order. -/
def feedChunks : Except Err S → List (List I) → Except Err S × List O
  | s, [] => (s, [])
  | s, chunk :: chunks =>
    let head := m.feed s chunk
    let tail := feedChunks head.1 chunks
    (tail.1, head.2 ++ tail.2)

/-- Deliver EOF once, only to a live reader. Preserve everything committed. -/
def complete : Except Err S × List O → Except Err Unit × List O
  | (.error e, out) => (.error e, out)
  | (.ok s, out) =>
    let last := m.finish s
    (last.1, out ++ last.2)

/-- Complete observation, including the emitted prefix on failure. -/
def run (input : List I) : Except Err Unit × List O :=
  m.complete (m.feed (.ok m.init) input)

def runChunks (chunks : List (List I)) : Except Err Unit × List O :=
  m.complete (m.feedChunks (.ok m.init) chunks)

/-- Whole-input partial function. A failed prefix is no complete parse, so
this projection deliberately discards both the prefix and the diagnostic. -/
def parse? (input : List I) : Option (List O) :=
  match m.run input with
  | (.ok (), out) => some out
  | (.error _, _) => none

end Machine
end Silmaril.Formats.Parser.Event
