module

public import Silmaril.Formats.TextDecoder.Partial.Defs
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# Categories of character decoders

A *decoder* with target `τ` is a source alphabet `X.Src` together with a
decoding function `X.dec : X.Src → τ` (`Decoder τ`).  For `τ = Char` these are
the arbitrary total character decoders, for `τ = Option Char` the partial ones;
string decoders (`τ = String`) reuse the same construction in
`Silmaril.Formats.TextDecoder.String.Defs`.

## Morphisms are renamings

A morphism `f : X ⟶ Y` is a **renaming** of source symbols,
`f.ren : X.Src → Y.Src`, that decodes the same way:
`Y.dec (f.ren a) = X.dec a` (`Decoder.Hom`).  The direction is the direction of
the symbol map: `X` is decoded by first renaming into `Y`'s alphabet and then
decoding with `Y`, so a morphism `X ⟶ Y` exhibits `X` as a re-indexed part of
`Y` (its value set is contained in `Y`'s).  `Decoder τ` is the slice category of
`Type` over `τ` (Mathlib's `Over τ`), presented with a plain function so that
no `Type`-category morphism wrappers are needed.

**Partial semantics.**  For partial decoders (`τ = Option β`) a strict renaming
preserves *both* successes and failures: an input rejected by `X` must be sent
to one rejected by `Y`.  The lax alternative (`LaxDecoder β`) only requires
that successes are preserved: `X.dec a = some b → Y.dec (f.ren a) = some b`;
rejected inputs may be renamed to anything.

## Inclusions (the honest diagram)

```
InjCharDecoder ──ι──▶ CharDecoder ──post some──▶ PCharDecoder ──strictToLax──▶ LaxCharDecoder
                                                     ▲                               ▲
                     FixedDecoder α (Option Char) ───┘ (induced)   PDec α Char ──────┘ extToLax
                     WidthDecoder Char ─────────────┘ (induced)
```

* `ι` (injective decoders) — full subcategory: full, faithful, injective on
  objects.  Hom-sets into an injective decoder have at most one element.
* `post some` (total as partial) — faithful, *full* (because `some` is
  injective), injective on objects; not essentially surjective: no morphism
  leaves a decoder that rejects an input towards a total one.
* `strictToLax` — identity on objects, faithful, *not full*.
* `FixedDecoder α τ` (decoders with source alphabet exactly `α`: `Nat`,
  `List UInt8`, `String`, `UInt8/16/32`, `BitVec n`) and `WidthDecoder β`
  (bundled pairs `(n, BitVec n → Option β)`) — induced categories, i.e.
  specializations: the inclusion is full and faithful, and the morphisms are
  all renamings `α → α` (resp. `BitVec n → BitVec m`) that preserve decoding.
* `extToLax α` — a fixed domain also carries the graph-extension order of
  `PDec α β`; sending `d ≤ e` to the identity renaming is a functor into the lax
  category that is faithful but *not full*
  (non-identity lax renamings `α → α` exist).  It does **not** land in the
  strict category: `d ≤ e` with `d ≠ e` gives no strict identity renaming.

The full/faithful/non-full facts are proved in `Thms`.
-/

@[expose] public section

namespace Silmaril.Formats.TextDecoder

open CategoryTheory

/-- A decoder with target `τ`: a source alphabet and a decoding function. -/
structure Decoder (τ : Type) where
  /-- The source alphabet. -/
  Src : Type
  /-- The decoding function. -/
  dec : Src → τ

namespace Decoder

variable {τ τ' : Type}

/-- A renaming `X ⟶ Y`: a map of source alphabets that preserves decoding,
`Y.dec (ren a) = X.dec a`. -/
@[ext] structure Hom (X Y : Decoder τ) where
  /-- The symbol map. -/
  ren : X.Src → Y.Src
  /-- Decoding after renaming is decoding. -/
  comm : ∀ a, Y.dec (ren a) = X.dec a

instance : Category (Decoder τ) where
  Hom := Hom
  id _ := ⟨id, fun _ => rfl⟩
  comp f g := ⟨g.ren ∘ f.ren, fun a => (g.comm _).trans (f.comm a)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[ext] theorem hom_ext {X Y : Decoder τ} {f g : X ⟶ Y} (h : f.ren = g.ren) : f = g :=
  Hom.ext h

@[simp] theorem id_ren (X : Decoder τ) : (𝟙 X : X ⟶ X).ren = id := rfl

@[simp] theorem comp_ren {X Y Z : Decoder τ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).ren = g.ren ∘ f.ren := rfl

/-- Post-compose every decoder with a map of targets. -/
def post (g : τ → τ') : Decoder τ ⥤ Decoder τ' where
  obj X := ⟨X.Src, g ∘ X.dec⟩
  map f := ⟨f.ren, fun a => congrArg g (f.comm a)⟩

/-- The property of having an injective decoding function. -/
def IsInjective (τ : Type) : ObjectProperty (Decoder τ) := fun X => Function.Injective X.dec

/-- The values a decoder produces. -/
def values (X : Decoder τ) : Set τ := Set.range X.dec

end Decoder

/-- Injective decoders: the full subcategory of `Decoder τ`. -/
abbrev InjDecoder (τ : Type) := (Decoder.IsInjective τ).FullSubcategory

/-! ## Lax renamings of partial decoders -/

/-- Partial decoders with lax renamings (successes preserved, failures not). -/
structure LaxDecoder (β : Type) where
  /-- The underlying partial decoder. -/
  toDecoder : Decoder (Option β)

namespace LaxDecoder

variable {β : Type}

/-- A lax renaming: decoded inputs are renamed to inputs that decode the same way. -/
@[ext] structure Hom (X Y : LaxDecoder β) where
  /-- The symbol map. -/
  ren : X.toDecoder.Src → Y.toDecoder.Src
  /-- Successes are preserved. -/
  preserves : Extends X.toDecoder.dec (Y.toDecoder.dec ∘ ren)

instance : Category (LaxDecoder β) where
  Hom := Hom
  id _ := ⟨id, fun _ _ h => h⟩
  comp f g := ⟨g.ren ∘ f.ren, fun a b h => g.preserves _ b (f.preserves a b h)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[ext] theorem hom_ext {X Y : LaxDecoder β} {f g : X ⟶ Y} (h : f.ren = g.ren) : f = g :=
  Hom.ext h

/-- Every strict renaming is lax. -/
def strictToLax (β : Type) : Decoder (Option β) ⥤ LaxDecoder β where
  obj X := ⟨X⟩
  map f := ⟨f.ren, fun a b h => (f.comm a).trans h⟩

/-- A fixed source `α` with its graph-extension order, as identity renamings. -/
def extToLax (α β : Type) : PDec α β ⥤ LaxDecoder β where
  obj d := ⟨⟨α, d.run⟩⟩
  map h := ⟨id, leOfHom h⟩

end LaxDecoder

/-! ## Fixed source alphabets and fixed widths -/

/-- Decoders whose source alphabet is exactly `α`, with all decoding-preserving
renamings `α → α`: an induced (full) subcategory of `Decoder τ`. -/
abbrev FixedDecoder (α τ : Type) := InducedCategory (Decoder τ) (fun d : α → τ => ⟨α, d⟩)

/-- Bundled fixed-width decoders: a width `n` and a partial decoder on `BitVec n`. -/
def WidthDecoder (β : Type) : Type := Σ n : Nat, (BitVec n → Option β)

/-- The underlying partial decoder of a bundled fixed-width decoder. -/
def WidthDecoder.toDecoder {β : Type} (X : WidthDecoder β) : Decoder (Option β) :=
  ⟨BitVec X.1, X.2⟩

/-- Fixed-width decoders with all renamings `BitVec n → BitVec m` that preserve
decoding: an induced (full) subcategory of partial decoders. -/
abbrev WidthDecoderCat (β : Type) := InducedCategory (Decoder (Option β)) (WidthDecoder.toDecoder)

/-! ## Character decoder categories -/

/-- Arbitrary total character decoders `α → Char`. -/
abbrev CharDecoder := Decoder Char

/-- Injective total character decoders. -/
abbrev InjCharDecoder := InjDecoder Char

/-- Partial character decoders `α → Option Char` with strict renamings. -/
abbrev PCharDecoder := Decoder (Option Char)

/-- Partial character decoders with lax renamings. -/
abbrev LaxCharDecoder := LaxDecoder Char

/-- Total decoders as partial decoders (`post some`). -/
abbrev totalToPartial : CharDecoder ⥤ PCharDecoder := Decoder.post some

end Silmaril.Formats.TextDecoder
