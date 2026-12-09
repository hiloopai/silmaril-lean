module

public import Silmaril.Formats.JsonPointer.Defs

/-!
# Observational equivalence and extensionality definitions for RFC 6901

Defines the observation predicates and explicit carrier extensionality hypotheses
used in `Silmaril.Formats.JsonPointer.Thms`:

* `OrderedScalar` and `OrderedJson.scalarObs`: scalar payload observation at leaves.
* `OrderedJson.ExtEq`: structural equivalence of `OrderedJson` values up to object
  member order (and duplicate-key payload erasure, since RFC 6901 §4 rejects any
  duplicate matching member name with its multiplicity).
* `ObsResultEq`, `PointerObsEq`, and `DocumentObsEq`: RFC 6901 pointer-level
  observational equivalence for values and raw UTF-8 JSON byte documents.
* `ExtensionalJsonCarrier`: explicit carrier-level extensionality hypothesis for
  arbitrary `JsonPointerView V` instances.
-/

@[expose] public section

namespace Silmaril.Formats.JsonPointer

universe u v

/-! ## Scalar observation for `OrderedJson` -/

/-- Observable scalar payload of an `OrderedJson` leaf. -/
inductive OrderedScalar where
  | null
  | bool (value : Bool)
  | number (lexeme : String)
  | str (value : String)
  deriving DecidableEq, BEq, Repr

/-- Extract the scalar payload of an `OrderedJson` value, or `none` for containers. -/
def OrderedJson.scalarObs : OrderedJson → Option OrderedScalar
  | .null => some .null
  | .bool b => some (.bool b)
  | .number s => some (.number s)
  | .str s => some (.str s)
  | .array _ => none
  | .object _ => none

/-! ## Structural observational equivalence for `OrderedJson` -/

/-- Structural equivalence of `OrderedJson` values up to object member ordering
(and duplicate-member payload erasure, matching RFC 6901 §4). -/
inductive OrderedJson.ExtEq : OrderedJson → OrderedJson → Prop where
  | null : OrderedJson.ExtEq .null .null
  | bool (b : Bool) : OrderedJson.ExtEq (.bool b) (.bool b)
  | number (s : String) : OrderedJson.ExtEq (.number s) (.number s)
  | str (s : String) : OrderedJson.ExtEq (.str s) (.str s)
  | array {xs ys : List OrderedJson}
      (hlen : xs.length = ys.length)
      (helem : ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length),
        OrderedJson.ExtEq xs[i] ys[i]) :
      OrderedJson.ExtEq (.array xs) (.array ys)
  | object {ms₁ ms₂ : List (String × OrderedJson)}
      (hmissing : ∀ k : String,
        lookupMembers ms₁ k = .missing ↔ lookupMembers ms₂ k = .missing)
      (hdup : ∀ (k : String) (c : Nat),
        lookupMembers ms₁ k = .duplicate c ↔ lookupMembers ms₂ k = .duplicate c)
      (huniq : ∀ (k : String) (v₁ v₂ : OrderedJson),
        lookupMembers ms₁ k = .unique v₁ → lookupMembers ms₂ k = .unique v₂ →
        OrderedJson.ExtEq v₁ v₂) :
      OrderedJson.ExtEq (.object ms₁) (.object ms₂)

/-! ## RFC 6901 pointer-level observational equivalence -/

/-- Two `OrderedJson` resolution outcomes are observationally equivalent iff they
either both fail with the exact same `ResolveError`, or both succeed with values
having the same `ValueKind` and equal `scalarObs`. -/
def ObsResultEq : Except ResolveError OrderedJson → Except ResolveError OrderedJson → Prop
  | .error e₁, .error e₂ => e₁ = e₂
  | .ok v₁, .ok v₂ => kind v₁ = kind v₂ ∧ v₁.scalarObs = v₂.scalarObs
  | _, _ => False

/-- Two `OrderedJson` documents are RFC 6901 pointer-observationally equivalent iff
every `JsonPointer` yields observationally equivalent outcomes. -/
def PointerObsEq (d₁ d₂ : OrderedJson) : Prop :=
  ∀ ptr : JsonPointer, ObsResultEq (resolve d₁ ptr) (resolve d₂ ptr)

/-- Observational equivalence of two `DocumentError`-wrapped `OrderedJson` resolution
results (from raw byte document APIs). -/
def DocumentObsEq : Except DocumentError OrderedJson → Except DocumentError OrderedJson → Prop
  | .error e₁, .error e₂ => e₁ = e₂
  | .ok v₁, .ok v₂ => kind v₁ = kind v₂ ∧ v₁.scalarObs = v₂.scalarObs
  | _, _ => False

/-! ## Generic carrier observational extensionality hypotheses -/

/-- Explicit extensionality hypotheses for an arbitrary `JsonPointerView V` carrier
with scalar observation type `S` and well-founded `depth`. -/
structure ExtensionalJsonCarrier (V : Type u) (S : Type v) [JsonPointerView V] where
  /-- Scalar payload observed at leaves (`some s` iff `kind v = .scalar`). -/
  scalarObs : V → Option S
  /-- Well-founded structural depth decreasing strictly on array/object children. -/
  depth : V → Nat
  depth_array_elem : ∀ {v : V} {elems : Array V} {i : Nat} (hi : i < elems.size),
    JsonPointerView.view v = .array elems → depth elems[i] < depth v
  depth_object_unique : ∀ {v child : V} {ms : List (String × V)} {k : String},
    JsonPointerView.view v = .object ms → lookupMembers ms k = .unique child →
    depth child < depth v
  /-- Two scalars with equal `scalarObs` are equal. -/
  ext_scalar : ∀ {v₁ v₂ : V},
    JsonPointerView.view v₁ = .scalar → JsonPointerView.view v₂ = .scalar →
    scalarObs v₁ = scalarObs v₂ → v₁ = v₂
  /-- Two arrays of equal length with element-wise equal elements are equal. -/
  ext_array : ∀ {v₁ v₂ : V} {xs ys : Array V},
    JsonPointerView.view v₁ = .array xs → JsonPointerView.view v₂ = .array ys →
    (hlen : xs.size = ys.size) →
    (∀ (i : Nat) (hx : i < xs.size) (hy : i < ys.size), xs[i] = ys[i]) →
    v₁ = v₂
  /-- Two objects with identical `lookupMembers` on every key are equal. -/
  ext_object : ∀ {v₁ v₂ : V} {ms₁ ms₂ : List (String × V)},
    JsonPointerView.view v₁ = .object ms₁ → JsonPointerView.view v₂ = .object ms₂ →
    (∀ k : String, lookupMembers ms₁ k = lookupMembers ms₂ k) →
    v₁ = v₂

/-- Observational equivalence of two `resolve` outcomes under a carrier `C`. -/
def CarrierObsResultEq {V : Type u} {S : Type v} [JsonPointerView V]
    (C : ExtensionalJsonCarrier V S) :
    Except ResolveError V → Except ResolveError V → Prop
  | .error e₁, .error e₂ => e₁ = e₂
  | .ok v₁, .ok v₂ => kind v₁ = kind v₂ ∧ C.scalarObs v₁ = C.scalarObs v₂
  | _, _ => False

/-- Two values of a carrier `C` are pointer-observationally equivalent iff every
`JsonPointer` yields observationally equivalent outcomes. -/
def CarrierPointerObsEq {V : Type u} {S : Type v} [JsonPointerView V]
    (C : ExtensionalJsonCarrier V S) (v₁ v₂ : V) : Prop :=
  ∀ ptr : JsonPointer, CarrierObsResultEq C (resolve v₁ ptr) (resolve v₂ ptr)

/-- Shift the 0-based `step` field of a `ResolveError` by `δ`. -/
def shiftResolveError (δ : Nat) : ResolveError → ResolveError
  | .notAContainer s t => .notAContainer (s + δ) t
  | .missingMember s t => .missingMember (s + δ) t
  | .duplicateMember s t c => .duplicateMember (s + δ) t c
  | .invalidArrayIndex s t e => .invalidArrayIndex (s + δ) t e
  | .afterLastArrayElement s => .afterLastArrayElement (s + δ)
  | .arrayIndexOutOfBounds s i l => .arrayIndexOutOfBounds (s + δ) i l

end Silmaril.Formats.JsonPointer
