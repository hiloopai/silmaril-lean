module

public import Silmaril.Formats.TextDecoder.Char.Defs
public import Mathlib.Algebra.FreeMonoid.Basic

/-!
# String decoders and the concatenation functor

String decoders are decoders whose target is a monoid of texts.  Everything is
stated for an arbitrary target monoid `τ`, so the same definitions serve Lean
`String` (under the scoped monoid `stringMonoid`: `*` is `++`, `1` is `""`) and
true byte strings `ByteString = FreeMonoid UInt8` (`*` is list append).

## Categories

* `Decoder τ` (from `Char.Defs`) — arbitrary symbol decoders `α → τ`;
  `InjDecoder τ` the injective ones.  `StrDecoder`/`InjStrDecoder` for
  `τ = String`.
* `ListDecoder τ` — sequence decoders `D : List α → τ`.  A morphism `X ⟶ Y` is
  a *symbol* renaming `r : X.Src → Y.Src` with `Y.dec (l.map r) = X.dec l`.
* `MonDecoder τ` — decoders `D : M → τ` on a monoid `M`.  A morphism is a monoid
  homomorphism `h : M →* N` with `Y.dec ∘ h = X.dec`.
* `ListHomDecoder τ`, `MonHomDecoder τ` — the full subcategories on decoders
  that are monoid homomorphisms (`D [] = 1`, `D (l ++ l') = D l * D l'`;
  `D 1 = 1`, `D (m * m') = D m * D m'`).

## Concatenation

`concat d l = (l.map d).prod` decodes a sequence of symbols symbol by symbol and
concatenates.  It is a functor

`concatFunctor : Decoder τ ⥤ ListDecoder τ`,  `(α, d) ↦ (α, concat d)`,  `r ↦ r`,

which lands in the homomorphism subcategory (`concatHomFunctor`), followed by

`freeMonoidFunctor : ListDecoder τ ⥤ MonDecoder τ`,  `(α, D) ↦ (FreeMonoid α, D ∘ toList)`,
`r ↦ FreeMonoid.map r`,

whose composite sends `d` to `FreeMonoid.lift d` (`Thms`).

**Injectivity is not preserved**: `d = ["a", "b", "ab"]` is injective but
`concat d [0, 1] = concat d [2]` (`Thms`).  It is preserved for prefix-free
codes with non-empty codewords, in particular for injective character
decoders (codewords of length one) and for injective fixed-length codes.
-/

@[expose] public section

namespace Silmaril.Formats.TextDecoder

open CategoryTheory

/-! ## Target monoids -/

/-- Lean strings under concatenation.  Scoped: open
`Silmaril.Formats.TextDecoder` to use `String` as a target monoid. -/
scoped instance stringMonoid : Monoid String where
  mul := (· ++ ·)
  one := ""
  mul_assoc _ _ _ := String.append_assoc
  one_mul _ := String.empty_append
  mul_one _ := String.append_empty

/-- True byte strings: the free monoid on octets. -/
abbrev ByteString := FreeMonoid UInt8

/-! ## Concatenation -/

/-- Decode each symbol and concatenate. -/
def concat {α τ : Type} [Monoid τ] (d : α → τ) (l : List α) : τ := (l.map d).prod

/-- A word code is prefix-free when no codeword is a prefix of a different one. -/
def PrefixFree {α σ : Type} (d : α → List σ) : Prop := ∀ a b, d a <+: d b → a = b

/-- The standard counterexample: an injective code whose concatenation is not
(`"a" ++ "b" = "ab"`). -/
def abCode : Fin 3 → String
  | 0 => "a"
  | 1 => "b"
  | 2 => "ab"

/-- The same counterexample over true byte strings. -/
def abBytes : Fin 3 → ByteString
  | 0 => FreeMonoid.ofList [0x61]
  | 1 => FreeMonoid.ofList [0x62]
  | 2 => FreeMonoid.ofList [0x61, 0x62]

/-! ## Sequence decoders -/

/-- A decoder of sequences of symbols. -/
structure ListDecoder (τ : Type) where
  /-- The symbol alphabet. -/
  Src : Type
  /-- The decoding function on sequences. -/
  dec : List Src → τ

namespace ListDecoder

variable {τ : Type}

/-- A symbol renaming that preserves sequence decoding. -/
@[ext] structure Hom (X Y : ListDecoder τ) where
  /-- The symbol map. -/
  ren : X.Src → Y.Src
  /-- Decoding the renamed sequence is decoding. -/
  comm : ∀ l, Y.dec (l.map ren) = X.dec l

instance : Category (ListDecoder τ) where
  Hom := Hom
  id _ := ⟨id, fun l => by rw [List.map_id]⟩
  comp f g := ⟨g.ren ∘ f.ren, fun l => by rw [← List.map_map, g.comm, f.comm]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[ext] theorem hom_ext {X Y : ListDecoder τ} {f g : X ⟶ Y} (h : f.ren = g.ren) : f = g :=
  Hom.ext h

/-- Sequence decoders that are monoid homomorphisms `FreeMonoid Src → τ`. -/
def IsHom (τ : Type) [Monoid τ] : ObjectProperty (ListDecoder τ) := fun X =>
  X.dec [] = 1 ∧ ∀ l l', X.dec (l ++ l') = X.dec l * X.dec l'

end ListDecoder

/-- Sequence decoders that are monoid homomorphisms. -/
abbrev ListHomDecoder (τ : Type) [Monoid τ] := (ListDecoder.IsHom τ).FullSubcategory

/-! ## Monoid decoders -/

/-- A decoder on a monoid of inputs. -/
structure MonDecoder (τ : Type) where
  /-- The input monoid. -/
  Src : Type
  [inst : Monoid Src]
  /-- The decoding function. -/
  dec : Src → τ

attribute [instance] MonDecoder.inst

namespace MonDecoder

variable {τ : Type}

/-- A monoid homomorphism that preserves decoding. -/
@[ext] structure Hom (X Y : MonDecoder τ) where
  /-- The homomorphism of inputs. -/
  hom : X.Src →* Y.Src
  /-- Decoding after the homomorphism is decoding. -/
  comm : ∀ m, Y.dec (hom m) = X.dec m

instance : Category (MonDecoder τ) where
  Hom := Hom
  id _ := ⟨MonoidHom.id _, fun _ => rfl⟩
  comp f g := ⟨g.hom.comp f.hom, fun m => (g.comm _).trans (f.comm m)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[ext] theorem hom_ext {X Y : MonDecoder τ} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- Monoid decoders that are monoid homomorphisms. -/
def IsHom (τ : Type) [Monoid τ] : ObjectProperty (MonDecoder τ) := fun X =>
  X.dec 1 = 1 ∧ ∀ m m', X.dec (m * m') = X.dec m * X.dec m'

end MonDecoder

/-- Monoid decoders that are monoid homomorphisms. -/
abbrev MonHomDecoder (τ : Type) [Monoid τ] := (MonDecoder.IsHom τ).FullSubcategory

/-! ## String-valued aliases -/

/-- Arbitrary string decoders `α → String`. -/
abbrev StrDecoder := Decoder String

/-- Injective string decoders. -/
abbrev InjStrDecoder := InjDecoder String

/-- Sequence-to-string decoders `List α → String`. -/
abbrev ListStrDecoder := ListDecoder String

/-- Monoid-to-string decoders `M → String`. -/
abbrev MonStrDecoder := MonDecoder String

/-- Symbol-to-bytes decoders `α → ByteString` (e.g. per-character encoders). -/
abbrev ByteStrDecoder := Decoder ByteString

end Silmaril.Formats.TextDecoder
