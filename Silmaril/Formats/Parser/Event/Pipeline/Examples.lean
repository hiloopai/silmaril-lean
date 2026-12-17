module

import Silmaril.Formats.Parser.Event.Pipeline.Thms
import Silmaril.Formats.Parser.Event.Incremental.Examples
import Silmaril.Formats.Parser.Event.Examples

/-!
# One decimal record with an optional period

The lexer recognizes numbers and periods. The parser checks token order and
commits payload and stop events. The record fold reconstructs the AST from
the resulting complete event list. The parser stores only its phase.
-/

namespace Silmaril.Formats.Parser.Event.Examples

inductive Phase where
  | empty | numbered | ended

inductive Fault where
  | missing | trailing

def parser : Machine Phase Token Mark Fault where
  init := .empty
  step
    | .empty, .number n => (.ok .numbered, [.payload n])
    | .empty, .period => (.error .missing, [])
    | .numbered, .period => (.ok .ended, [.stop])
    | _, _ => (.error .trailing, [])
  finish
    | .empty => (.error .missing, [])
    | .numbered => (.ok (), [.stop])
    | .ended => (.ok (), [])

def reader := lexer.pipe parser

-- The complete record has already been emitted before EOF.
example : reader.feed (.ok reader.init) ['1', '2', '.'] =
    (.ok (none, .ended), [.payload 12, .stop]) := rfl

-- Without a period, lexer EOF emits the number and parser EOF emits the stop.
example : reader.runChunks [['1'], [], ['2']] = (.ok (), [.payload 12, .stop]) := rfl

-- An upstream failure after committing a number suppresses the parser's stop.
example : reader.run ['1', '!'] = (.error (.inl '!'), [.payload 1]) := rfl

-- The lexer commits a second number alongside its failure. The parser rejects
-- that number first, keeping the already delivered record.
example : reader.run ['1', '.', '2', '!'] =
    (.error (.inr .trailing), [.payload 1, .stop]) := rfl

example : reader.run [] = (.error (.inr .missing), []) := rfl

-- For any spelling of a single number, the structural fold recovers its value.
example (xs : List Char) (n : Nat) (h : lexer.parse? xs = some [.number n]) :
    (reader.parse? xs).bind record.decode = some (some n) := by
  rw [reader, Machine.pipe_parse?, h]
  rfl

end Silmaril.Formats.Parser.Event.Examples
