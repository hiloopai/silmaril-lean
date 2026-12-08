module

public import Silmaril.Formats.Compression.Lossless.Order.Defs
public import Silmaril.Formats.Compression.Lossless.Rel.Defs

/-! # Lawful (lossless) extensions and relational implementation validity

An `Extension` relates stored bytes to plain bytes. Extensions form a complete
lattice under inclusion (`Lossless.Order`). That lattice is the **relation**
layer; it says nothing about losslessness.

An extension is **lawful** when it is right-unique from stored to plain
(`Rel.Lawful`, generic in the plaintext type): two plaintexts admitted by the
same stored bytes are equal. One plaintext may have
many stored forms. Lawfulness is not closed under the relation lattice:

- Meets are lawful as soon as one argument is. An arbitrary meet is lawful if
  some member is, so the set must be nonempty. The empty meet is `⊤`, which is
  not lawful (`Thms.top_not_lawful`).
- A join of lawful extensions is lawful exactly when they are **compatible**:
  no stored bytes admitted by both denote different plaintexts. Conflicting
  extensions have no lawful upper bound at all, so lawful extensions under
  inclusion do not form a lattice.
- Below a fixed lawful base `B`, every extension is lawful, and the interval
  `Set.Iic B` is a genuine complete lattice of lawful extensions.

The partial↔total bottom-fill adjunctions use only the order and `⊥`, which is
lawful, so they need no joins of lawful extensions.

**Implementations** (`Run ε I O`) are relations, possibly nondeterministic, from
inputs to `Except` outcomes. A decoder runs `Bytes → α`, an encoder `α → Bytes`;
`Impl ε` is the byte-to-byte instance. Soundness constrains only successful outcomes:

- a decoder is sound for `e` when every `.ok plain` it may return for `stored`
  lies in the decode fibre, `e stored plain`;
- an encoder is sound when every `.ok stored` it may return for `plain` lies in
  the encode fibre, `e stored plain`.

Errors are unconstrained. Determinism, progress, completeness and round trip
are separate, stronger claims. `ofFunction` and `ofWhole` adapt deterministic
functions. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lossless

universe u v w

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

/-- A deterministic byte decoder from a `Checker` (`none` read as the unit error). -/
def ofWhole (run : Checker) : Impl Unit := fun input o =>
  match run input with
  | some out => o = .ok out
  | none => o = .error ()

end Run

/-- Every bound extension of the table is lawful. -/
def Table.Lawful {α : Type v} {Id : Type} (t : Table α Id) : Prop :=
  ∀ id e, t.lookup id = some e → e.Lawful

end Silmaril.Formats.Compression.Lossless
