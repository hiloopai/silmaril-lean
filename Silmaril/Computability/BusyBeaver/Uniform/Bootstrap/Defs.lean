module

public import Silmaril.Computability.BusyBeaver.Uniform.Defs

@[expose] public section

namespace Silmaril.Computability.BusyBeaver.TableCode

/-- Write the word from left to right, rewind to cell zero, and enter the shifted body. -/
def loadedEntry (body : TableCode) (start : Nat) (word : List Nat) (q a : Nat) :
    Option InstructionCode :=
  let width := word.length
  let offset := width + width
  if q < width then
    some (word.getD q 0, true, q + 1)
  else if q < offset then
    some (a, false, if q + 1 < offset then q + 1 else offset + start)
  else
    (body.entry (q - offset) a).map fun (w, d, t) => (w, d, offset + t % (body.1 + 1))

/-- Materialize the startup and body in a single uniform code. For the startup contract the
word is nonempty and the entry state and all word symbols lie within the body dimensions. -/
def load (body : TableCode) (start : Nat) (word : List Nat) : TableCode :=
  let maxState := word.length + word.length + body.1
  (maxState, body.2.1, (List.range (maxState + 1)).map fun q =>
    (List.range (body.2.1 + 1)).map (body.loadedEntry start word q))

end Silmaril.Computability.BusyBeaver.TableCode
