module

public import Silmaril.Formats.Compression.Lossless.Order.Defs
public import Silmaril.Formats.Compression.Lossless.Rel.Defs
public import Silmaril.Formats.Compression.Lossless.Core.Defs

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

namespace Run

/-- A deterministic byte decoder from a `Checker` (`none` read as the unit error). -/
def ofWhole (run : Checker) : Impl Unit := fun input o =>
  match run input with
  | some out => o = .ok out
  | none => o = .error ()

end Run

/-- Every bound extension of the table is lawful. -/
def Table.Lawful {α : Type v} {Id : Type} (t : Table α Id) : Prop :=
  ∀ id e, t.lookup id = some e → e.Lawful

/-- The bundled code bound to `id` in a lawful table, or `none` if `id` is missing. -/
def Table.code {α : Type v} {Id : Type} (t : Table α Id) (lawful : t.Lawful) (id : Id) : Option (Lossless α) :=
  match h : t.lookup id with
  | .some e => .some ⟨e, lawful id e h⟩
  | .none => .none

end Silmaril.Formats.Compression.Lossless
