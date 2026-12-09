module

public import Silmaril.Formats.Cbor.Events.Defs

/-!
# Checking definite CBOR events

The stack describes what is still owed. An item slot consumes a scalar, or expands
to the children and matching end of a container. A tag leaves its slot open.
Counts are stored as numbers, even for a map with nearly 2^64 pairs.
-/

@[expose] public section

namespace Silmaril.Formats.Cbor.Events.Definite

/-- Outstanding items and explicit container ends, innermost first. -/
inductive Stack where
  | done
  | items (extra : Nat) (tail : Stack)
  | endArray (count : Nat) (tail : Stack)
  | endMap (pairs : Nat) (tail : Stack)
  deriving DecidableEq, Repr

/-- `items k tail` expects one item followed by `k` more. -/
def slots : Nat → Stack → Stack
  | 0, tail => tail
  | k + 1, tail => .items k tail

def initial : Stack := slots 1 .done

/-- Check one event and advance the stack. Neither a key nor a tag is restricted
to scalar content. Indefinite forms and unbounded payloads fail. -/
def step : Stack → Event → Option Stack
  | .done, _ => none
  | .endArray n s, e => if e = .endArray (some n) then some s else none
  | .endMap n s, e => if e = .endMap (some n) then some s else none
  | .items k s, e =>
    if e.Bounded then
      let rest := slots k s
      match e with
      | .uint _ | .nint _ | .bytes _ | .text _ | .simple _ | .float _ _ => some rest
      | .tag _ => some (.items k s)
      | .beginArray (some n) => some (slots n (.endArray n rest))
      | .beginMap (some n) => some (slots (2 * n) (.endMap n rest))
      | _ => none
    else none

/-- Fold one chunk. A successful result may still require more events. -/
def run (s : Stack) (es : List Event) : Option Stack := es.foldlM step s

/-- Accept exactly one complete definite item. -/
def valid (es : List Event) : Bool := decide (run initial es = some .done)

/-- Batch reconstruction via the existing definite codec. Checking the events first
is essential because definite end events have empty encodings. -/
def ofEvents (es : List Event) : Option Value :=
  if valid es then decode (encodeEvents es) else none

end Silmaril.Formats.Cbor.Events.Definite

end
