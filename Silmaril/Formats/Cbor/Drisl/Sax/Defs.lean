module

public import Silmaril.Formats.Cbor.Drisl.Events.Defs
public import Silmaril.Formats.Cbor.Drisl.Model.Defs
public import Silmaril.Formats.Cbor.Events.Defs

/-! Forward translation of definite CBOR events into counted DRISL events.
The CBOR producer is responsible for shortest heads and bounded arguments. -/

@[expose] public section

namespace Silmaril.Formats.Cbor.Drisl.Sax

/-- What must arrive next. Only open containers, counts and the previous
encoded key of each open map are retained. A tag awaits its payload. -/
inductive State where
  | done
  | value (next : State)
  | link (next : State)
  | items (size remaining : Nat) (next : State)
  | key (size afterKey : Nat) (prev : Option (List UInt8)) (next : State)
  | endMap (size : Nat) (next : State)
  deriving DecidableEq

def initial : State := .value .done

def State.fields (size remaining : Nat) (prev : Option (List UInt8)) (next : State) : State :=
  match remaining with
  | 0 => .endMap size next
  | k + 1 => .key size k prev next

variable {N L : Type} (num : CborCodec N) (cid : CidCodec L)

def leaf (next : State) (v : Value) : Option (State × List (Events.Event N L)) :=
  (readCborLeaf? num cid v).map fun x => (next, [.scalar x])

def startValue (next : State) : Cbor.Event → Option (State × List (Events.Event N L))
  | .beginArray (some n) => some (.items n n next, [.beginArray n])
  | .beginMap (some n) => some (.fields n n none next, [.beginMap n])
  | .tag 42 => some (.link next, [])
  | .uint n => leaf num cid next (.uint n)
  | .nint n => leaf num cid next (.nint n)
  | .bytes b => leaf num cid next (.bytes b)
  | .text t => leaf num cid next (.text t)
  | .simple n => leaf num cid next (.simple n)
  | .float w bits => leaf num cid next (.float w bits)
  | _ => none

/-- Consume one CBOR event. Emission is provisional until the stream ends
in `.done`. In particular a link's tag alone emits nothing. -/
def step : State → Cbor.Event → Option (State × List (Events.Event N L))
  | .value next, e => startValue num cid next e
  | .items n (k+1) next, e => startValue num cid (.items n k next) e
  | .items n 0 next, .endArray (some m) => if m = n then some (next, [.endArray]) else none
  | .key n k prev next, .text b => do
    let name ← String.fromUTF8? b.toByteArray
    let encoded := (Value.text b).encode
    if prev.all (lexLt · encoded) then
      some (.value (.fields n k (some encoded) next), [.key name])
    else none
  | .endMap n next, .endMap (some m) => if m = n then some (next, [.endMap]) else none
  | .link next, .bytes (0 :: b) => (cid.parse? b).map fun x => (next, [.scalar (.link x)])
  | _, _ => none

/-- Consume a chunk, including chunks which end between a tag and its payload. -/
def feed (s : State) : List Cbor.Event → Option (State × List (Events.Event N L))
  | [] => some (s, [])
  | e :: es => do
    let (t, out) ← step num cid s e
    let (u, rest) ← feed t es
    some (u, out ++ rest)

/-- Translate exactly one complete item. -/
def translate (es : List Cbor.Event) : Option (List (Events.Event N L)) := do
  let (.done, out) ← feed num cid initial es | none
  some out

/-- Standard numeric codecs never interpret tagged values as numbers. -/
def RejectsTags (num : CborCodec N) : Prop :=
  ∀ tag v, num.readNumber? (.tag tag v) = none

end Silmaril.Formats.Cbor.Drisl.Sax
