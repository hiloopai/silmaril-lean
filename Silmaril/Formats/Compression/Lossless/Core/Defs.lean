module

public import Silmaril.Formats.Compression.Lossless.Rel.Defs
public import Silmaril.Formats.Compression.Lossless.Reindex.Defs

/-! # The minimal lossless core

Mathlib-free. Imported by the rest of `Compression.Lossless` and usable on its
own through the `Silmaril.Formats.Compression.Lossless.Core` root.

- `Lossless α`: a relation `Rel α = Bytes → α → Prop` from the fixed byte
  representation to a generic plaintext, bundled with its lawfulness (each
  stored form denotes at most one plaintext). This is the public type of
  lossless codes.
- `identity`, `andThen` (encode, then encode the intermediate bytes again) and
  `push` (pushforward along a plaintext map) build codes.
- `Run ε I O` are possibly nondeterministic implementations. Decoder and
  encoder soundness constrain only successful outcomes, to lie in the
  relation's fibres. Completeness, determinism, progress and round trip are
  separate claims. `Impl ε` is the byte-to-byte instance used by the raw codec
  tables. -/

@[expose] public section

namespace Silmaril.Formats.Compression

universe u v w

/-- A lawful lossless code: stored bytes related to the plaintexts they denote,
at most one plaintext per stored form. -/
structure Lossless (α : Type u) where
  rel : Lossless.Rel α
  lawful : rel.Lawful

namespace Lossless

variable {α : Type u} {β : Type v}

/-- Codes are determined by their relations. -/
@[ext] theorem ext {L M : Lossless α} (h : L.rel = M.rel) : L = M := by
  cases L; cases M; cases h; rfl

/-- The identity byte code. -/
def identity : Lossless Bytes := ⟨Rel.identity, fun hx hy => hx.trans hy.symm⟩

/-- Sequential composition: lawful through both stages. -/
def andThen (L : Lossless α) (C : Lossless Bytes) : Lossless α :=
  ⟨L.rel.andThen C.rel, by
    rintro x y stored ⟨mid, hc, hx⟩ ⟨mid', hc', hy⟩
    have same : mid = mid' := C.lawful hc hc'
    subst same
    exact L.lawful hx hy⟩

/-- Push a code forward along any plaintext map. -/
def push (f : α → β) (L : Lossless α) : Lossless β :=
  ⟨Rel.push f L.rel, by
    rintro _ _ stored ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩
    rw [L.lawful hx hx']⟩

/-- A possibly nondeterministic implementation: the outcomes it may produce for an input. -/
abbrev Run (ε : Type u) (I : Type v) (O : Type w) := I → Except ε O → Prop

/-- Byte-to-byte implementations. -/
abbrev Impl (ε : Type) := Run ε Bytes Bytes

namespace Run

variable {ε : Type u} {α : Type v} {I : Type v} {O : Type w}

/-- A decoder's successful results lie in the decode fibre of the stored bytes. -/
def DecodeSound (decode : Run ε Bytes α) (R : Rel α) : Prop :=
  ∀ stored x, decode stored (.ok x) → R stored x

/-- An encoder's successful results lie in the encode fibre of the plaintext. -/
def EncodeSound (encode : Run ε α Bytes) (R : Rel α) : Prop :=
  ∀ x stored, encode x (.ok stored) → R stored x

/-- Every admitted pair is a possible successful decoder result. -/
def DecodeComplete (decode : Run ε Bytes α) (R : Rel α) : Prop :=
  ∀ stored x, R stored x → decode stored (.ok x)

/-- At most one outcome per input. -/
def Deterministic (impl : Run ε I O) : Prop :=
  ∀ input o o', impl input o → impl input o' → o = o'

/-- At least one outcome per input. -/
def Progress (impl : Run ε I O) : Prop := ∀ input, ∃ o, impl input o

/-- Decoding any successful encoding may succeed with the original plaintext. -/
def RoundTrip (encode : Run ε α Bytes) (decode : Run ε Bytes α) : Prop :=
  ∀ x stored, encode x (.ok stored) → decode stored (.ok x)

/-- A deterministic implementation from a function. -/
def ofFunction (f : I → Except ε O) : Run ε I O := fun input o => f input = o

end Run

end Lossless

end Silmaril.Formats.Compression
