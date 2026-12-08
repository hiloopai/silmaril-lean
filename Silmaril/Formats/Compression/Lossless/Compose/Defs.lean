module

public import Silmaril.Formats.Compression.Lossless.Bundled.Defs
public import Mathlib.Algebra.Group.Action.Defs

/-! # Sequential composition of lossless codes

`R.andThen C` first encodes a plaintext with `R : Rel α` into intermediate bytes,
then encodes those bytes with a byte codec `C : Rel Bytes`. Stored bytes
denote `x` when some intermediate denotes `x` under `R` and the stored bytes
denote that intermediate under `C`. For example, a `.tar.gz` profile is
`tar.andThen gzip`.

Uniqueness runs backward: the stored bytes fix the intermediate (`C` lawful),
which fixes the plaintext (`R` lawful).

- `Rel.identity : Rel Bytes` is the identity byte codec (`plain = stored`).
- Composition is associative, with `Rel.identity` as a two-sided unit.
- Byte endocodecs `Lossless Bytes` form a monoid. `C * D` means **`D` first,
  then `C`** (function-composition order), with unit `Lossless.identity`.
- The monoid acts on `Lossless α` by `C • L = L.andThen C`, so
  `(C * D) • L = C • (D • L)`.

Composition is of relations, not of sizes. The second codec's output depends
on the intermediate bytes, not only on their length. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lossless

universe u

variable {α : Type u}

/-- The identity byte code. -/
def identity : Lossless Bytes := ⟨Rel.identity, fun hx hy => hx.trans hy.symm⟩

/-- Sequential composition: lawful through both stages. -/
def andThen (L : Lossless α) (C : Lossless Bytes) : Lossless α :=
  ⟨L.rel.andThen C.rel, by
    rintro x y stored ⟨mid, hc, hx⟩ ⟨mid', hc', hy⟩
    have same : mid = mid' := C.lawful hc hc'
    subst same
    exact L.lawful hx hy⟩

/-- Byte endocodecs compose: `C * D` is `D` first, then `C`. -/
instance : Mul (Lossless Bytes) := ⟨fun C D => D.andThen C⟩

instance : One (Lossless Bytes) := ⟨identity⟩

/-- `C • L` encodes with `L`, then with `C`. -/
instance : SMul (Lossless Bytes) (Lossless α) := ⟨fun C L => L.andThen C⟩

end Silmaril.Formats.Compression.Lossless
