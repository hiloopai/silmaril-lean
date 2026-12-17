module

public import Silmaril.Formats.Cbor.Events.Defs

/-!
# Incremental tokens for definite CBOR with shortest heads

Each token is one existing event. A container start or a tag is complete as soon
as its head is complete. String payloads are buffered until the last byte.
The tokenizer has no nesting stack and never produces a synthetic end.
-/

@[expose] public section

namespace Silmaril.Formats.Cbor.Sax.Token

/-- An incomplete token. `extra` counts bytes due *after* the next byte.
Buffers are reversed so extending them takes constant time. -/
inductive State where
  | start
  | argument (first : UInt8) (extra : Nat) (rev : List UInt8)
  | payload (text : Bool) (extra : Nat) (rev : List UInt8)
  deriving DecidableEq, Repr

inductive Progress where
  | more (state : State)
  | token (event : Event)
  deriving DecidableEq, Repr

/-- Events represented by a single definite token. Payload bounds are separate. -/
def IsToken : Event → Prop
  | .uint _ | .nint _ | .bytes _ | .text _ | .beginArray (some _) | .beginMap (some _)
  | .tag _ | .simple _ | .float _ _ => True
  | _ => False

def stringEvent (text : Bool) (bytes : List UInt8) : Event :=
  if text then .text bytes else .bytes bytes

def payload (text : Bool) : Nat → Progress
  | 0 => .token (stringEvent text [])
  | k + 1 => .more (.payload text k [])

/-- Interpret a complete head. Only major types 2 and 3 owe payload bytes. -/
def interpret (mt ai n : Nat) : Progress :=
  match mt with
  | 0 => .token (.uint n)
  | 1 => .token (.nint n)
  | 2 => payload false n
  | 3 => payload true n
  | 4 => .token (.beginArray (some n))
  | 5 => .token (.beginMap (some n))
  | 6 => .token (.tag n)
  | _ => if ai ≤ 24 then .token (.simple n) else .token (.float (aiWidth ai) n)

/-- The bytes accounted for so far. The scanner uses this only to compare
a completed head with its preferred encoding, before buffering any payload. -/
def Progress.bytes : Progress → List UInt8
  | .token e => e.encode
  | .more .start => []
  | .more (.argument b _ rev) => b :: rev.reverse
  | .more (.payload text k rev) =>
      encodeHead (if text then 3 else 2) (rev.length + k + 1) ++ rev.reverse

/-- Share the raw argument reader. Reject overlong arguments and reserved
extended simple values. Float widths and bits stay as supplied. -/
def finishHead (first : UInt8) (ext : List UInt8) : Option Progress := do
  let ai := first.toNat % 32
  let mt := first.toNat / 32
  let (n, _) ← readArg ai ext
  if mt = 7 ∧ ai = 24 ∧ n < 32 then none
  else
    let p := interpret mt ai n
    if p.bytes = first :: ext then some p else none

/-- Feed one byte. `none` rejects the token. Restart at `.start` after a token. -/
def step : State → UInt8 → Option Progress
  | .start, b =>
    let ai := b.toNat % 32
    if ai < 24 then finishHead b []
    else (argWidth ai).map fun k => .more (.argument b (k - 1) [])
  | .argument b 0 rev, x => finishHead b (x :: rev).reverse
  | .argument b (k + 1) rev, x => some (.more (.argument b k (x :: rev)))
  | .payload text 0 rev, x => some (.token (stringEvent text (x :: rev).reverse))
  | .payload text (k + 1) rev, x => some (.more (.payload text k (x :: rev)))

/-- Read at most one token. Any bytes beyond its end fail. -/
def read (p : Progress) (bs : List UInt8) : Option Progress :=
  bs.foldlM (fun q b => match q with | .more s => step s b | .token _ => none) p

end Silmaril.Formats.Cbor.Sax.Token

end
