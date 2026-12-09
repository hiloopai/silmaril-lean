module

public import Silmaril.Formats.Json.Raw

/-! # Checked single-value paths into raw JSON

Keys are compared directly using their `BEq` instance. In particular, a
`KeyedJsonPath (List UInt16)` can name any UTF-16 code-unit sequence, including
unpaired surrogates. Lookup returns the original subtree with its scalar type.
-/

@[expose] public section

namespace Silmaril.Formats.RawJsonPath

universe u v w x

/-- A reached object has multiple members matching the requested key. -/
inductive LookupError (Key : Type v) where
  | duplicateKey (key : Key)
  deriving DecidableEq, Repr

variable {Key : Type v} {Scalar : Type u} {Name : Type w} {Error : Type x} [BEq Key]

/-- Map a step's key, keeping array indices as written. -/
def mapStep (encodeKey : Name → Key) : KeyedJsonStep Name → KeyedJsonStep Key
  | .index i => .index i
  | .key name => .key (encodeKey name)

/-- Resolve a step with a caller-supplied key encoding and duplicate diagnostic. -/
def resolveStepBy (encodeKey : Name → Key) (duplicateKey : Name → Error) :
    KeyedRawJson Key Scalar → KeyedJsonStep Name → Except Error (Option (KeyedRawJson Key Scalar))
  | .list items, .index i => .ok items.toList[i]?
  | .map entries, .key name =>
    let key := encodeKey name
    match entries.toEntries.filter (fun e => e.1 == key) with
    | [] => .ok none
    | [(_, child)] => .ok (some child)
    | _ :: _ :: _ => .error (duplicateKey name)
  | _, _ => .ok none

/-- Follow a path, stopping at the first missing step or duplicate diagnostic. -/
def resolveBy (encodeKey : Name → Key) (duplicateKey : Name → Error)
    (root : KeyedRawJson Key Scalar) :
    KeyedJsonPath Name → Except Error (Option (KeyedRawJson Key Scalar))
  | [] => .ok (some root)
  | step :: rest =>
    match resolveStepBy encodeKey duplicateKey root step with
    | .ok (some child) => resolveBy encodeKey duplicateKey child rest
    | .ok none => .ok none
    | .error e => .error e

/-- A missing key, wrong container, or out-of-range index gives `.ok none`.
Duplicate matches at the requested key give `.error`. -/
def resolveStep : KeyedRawJson Key Scalar → KeyedJsonStep Key →
    Except (LookupError Key) (Option (KeyedRawJson Key Scalar)) :=
  resolveStepBy id LookupError.duplicateKey

/-- An empty path gives the root. A present scalar, including JSON null for
scalar types that encode it, is returned as `.ok (some value)`. -/
def resolve : KeyedRawJson Key Scalar → KeyedJsonPath Key →
    Except (LookupError Key) (Option (KeyedRawJson Key Scalar)) :=
  resolveBy id LookupError.duplicateKey

/-- Project to successful values. Both absence and duplicate diagnostics give `none`. -/
def get? (root : KeyedRawJson Key Scalar) (steps : KeyedJsonPath Key) :
    Option (KeyedRawJson Key Scalar) :=
  match resolve root steps with
  | .ok result => result
  | .error _ => none

/-- Use the fallback on absence and propagate a duplicate diagnostic. -/
def getD (root : KeyedRawJson Key Scalar) (steps : KeyedJsonPath Key)
    (fallback : KeyedRawJson Key Scalar) : Except (LookupError Key) (KeyedRawJson Key Scalar) :=
  (resolve root steps).map (·.getD fallback)

/-- A successful edge selects an array entry or the sole matching object member. -/
inductive StepReaches : KeyedRawJson Key Scalar → KeyedJsonStep Key →
    KeyedRawJson Key Scalar → Prop where
  | index {items : RawSyn Key Scalar .arr} {i : Nat} {child : KeyedRawJson Key Scalar}
      (h : items.toList[i]? = some child) : StepReaches (.list items) (.index i) child
  | key {entries : RawSyn Key Scalar .obj} {key matched : Key} {child : KeyedRawJson Key Scalar}
      (h : entries.toEntries.filter (fun e => e.1 == key) = [(matched, child)]) :
      StepReaches (.map entries) (.key key) child

/-- A successful path composes edges, with the empty path staying at the root. -/
inductive Reaches : KeyedRawJson Key Scalar → KeyedJsonPath Key →
    KeyedRawJson Key Scalar → Prop where
  | nil (root : KeyedRawJson Key Scalar) : Reaches root [] root
  | cons {root child target : KeyedRawJson Key Scalar} {step : KeyedJsonStep Key}
      {rest : KeyedJsonPath Key} (edge : StepReaches root step child)
      (tail : Reaches child rest target) : Reaches root (step :: rest) target

end Silmaril.Formats.RawJsonPath
