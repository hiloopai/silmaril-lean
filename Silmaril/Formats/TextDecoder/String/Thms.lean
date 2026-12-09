module

public import Silmaril.Formats.TextDecoder.String.Defs
import Silmaril.Proofs.Formats.TextDecoder.String

/-!
# The concatenation functor and injectivity

* `concat d` is a monoid homomorphism on lists (`concat_nil`, `concat_append`),
  and every homomorphic sequence decoder is the concatenation of its values on
  singletons (`eq_concat_of_isHom`).
* `concatFunctor : Decoder τ ⥤ ListDecoder τ` (`(α, d) ↦ (α, concat d)`, a
  renaming `r` to `r`) lands in `ListHomDecoder τ` (`concatHomFunctor`).
* `freeMonoidFunctor : ListDecoder τ ⥤ MonDecoder τ`
  (`(α, D) ↦ (FreeMonoid α, D ∘ toList)`, `r ↦ FreeMonoid.map r`) restricts to the
  homomorphism subcategories (`freeMonoidHomFunctor`); the composite sends `d`
  to `FreeMonoid.lift d` (`concat_eq_lift`).
* **Injectivity.**  `concat d` injective implies `d` injective, but not
  conversely: `abCode = ["a", "b", "ab"]` (and `abBytes` over `ByteString`) is
  injective with non-injective concatenation.  Sufficient condition: non-empty
  codewords and `PrefixFree` (`concat_injective_of_prefixFree`,
  `concat_injective_string_of_prefixFree`); injective fixed-length codes are
  prefix-free (`prefixFree_of_length`), so concatenating an injective character
  decoder is injective (`concat_injective_of_char`).
-/

@[expose] public section

namespace Silmaril.Formats.TextDecoder

open CategoryTheory

variable {α σ τ : Type}

theorem concat_nil [Monoid τ] (d : α → τ) : concat d [] = 1 :=
  Proofs.Formats.TextDecoder.concat_nil d

theorem concat_append [Monoid τ] (d : α → τ) (l l' : List α) :
    concat d (l ++ l') = concat d l * concat d l' :=
  Proofs.Formats.TextDecoder.concat_append d l l'

theorem concat_singleton [Monoid τ] (d : α → τ) (a : α) : concat d [a] = d a :=
  Proofs.Formats.TextDecoder.concat_singleton d a

theorem concat_map [Monoid τ] {β : Type} (d : β → τ) (r : α → β) (l : List α) :
    concat d (l.map r) = concat (d ∘ r) l :=
  Proofs.Formats.TextDecoder.concat_map d r l

theorem concat_congr [Monoid τ] {d e : α → τ} (h : ∀ a, d a = e a) (l : List α) :
    concat d l = concat e l :=
  Proofs.Formats.TextDecoder.concat_congr h l

/-- A homomorphic sequence decoder is the concatenation of its singleton values. -/
theorem eq_concat_of_isHom [Monoid τ] {D : List α → τ} (h0 : D [] = 1)
    (hm : ∀ l l', D (l ++ l') = D l * D l') (l : List α) : D l = concat (fun a => D [a]) l :=
  Proofs.Formats.TextDecoder.eq_concat_of_isHom h0 hm l

theorem concat_eq_lift [Monoid τ] (d : α → τ) (m : FreeMonoid α) :
    concat d m.toList = FreeMonoid.lift d m :=
  Proofs.Formats.TextDecoder.concat_eq_lift d m

theorem injective_of_concat_injective [Monoid τ] {d : α → τ}
    (h : Function.Injective (concat d)) : Function.Injective d :=
  Proofs.Formats.TextDecoder.injective_of_concat_injective h

/-- The word version of concatenation. -/
theorem toList_concat (d : α → FreeMonoid σ) (l : List α) :
    (concat d l).toList = (l.map fun a => (d a).toList).flatten :=
  Proofs.Formats.TextDecoder.toList_concat d l

theorem flatten_injective_of_prefixFree {d : α → List σ} (hne : ∀ a, d a ≠ [])
    (hp : PrefixFree d) : Function.Injective (fun l : List α => (l.map d).flatten) :=
  Proofs.Formats.TextDecoder.flatten_injective_of_prefixFree hne hp

theorem concat_injective_of_prefixFree {d : α → FreeMonoid σ}
    (hne : ∀ a, (d a).toList ≠ []) (hp : PrefixFree fun a => (d a).toList) :
    Function.Injective (concat d) :=
  Proofs.Formats.TextDecoder.concat_injective_of_prefixFree hne hp

theorem prefixFree_of_length {d : α → List σ} {k : ℕ} (hlen : ∀ a, (d a).length = k)
    (hinj : Function.Injective d) : PrefixFree d :=
  Proofs.Formats.TextDecoder.prefixFree_of_length hlen hinj

theorem prefixFree_singleton {c : α → σ} (hc : Function.Injective c) :
    PrefixFree fun a => [c a] :=
  Proofs.Formats.TextDecoder.prefixFree_singleton hc

theorem toList_mul (s t : String) : (s * t).toList = s.toList ++ t.toList :=
  Proofs.Formats.TextDecoder.toList_mul s t

theorem toList_one : (1 : String).toList = [] :=
  Proofs.Formats.TextDecoder.toList_one

theorem toList_concat_string (d : α → String) (l : List α) :
    (concat d l).toList = (l.map fun a => (d a).toList).flatten :=
  Proofs.Formats.TextDecoder.toList_concat_string d l

theorem concat_injective_string_of_prefixFree {d : α → String}
    (hne : ∀ a, (d a).toList ≠ []) (hp : PrefixFree fun a => (d a).toList) :
    Function.Injective (concat d) :=
  Proofs.Formats.TextDecoder.concat_injective_string_of_prefixFree hne hp

/-- Concatenating an injective character decoder (one-character codewords)
is injective. -/
theorem concat_injective_of_char {c : α → Char} (hc : Function.Injective c) :
    Function.Injective (concat fun a => String.singleton (c a)) :=
  Proofs.Formats.TextDecoder.concat_injective_of_char hc

theorem abCode_injective : Function.Injective abCode :=
  Proofs.Formats.TextDecoder.abCode_injective

theorem abCode_concat : concat abCode [0, 1] = concat abCode [2] :=
  Proofs.Formats.TextDecoder.abCode_concat

theorem not_injective_concat_abCode : ¬ Function.Injective (concat abCode) :=
  Proofs.Formats.TextDecoder.not_injective_concat_abCode

theorem abBytes_injective : Function.Injective abBytes :=
  Proofs.Formats.TextDecoder.abBytes_injective

theorem abBytes_concat : concat abBytes [0, 1] = concat abBytes [2] :=
  Proofs.Formats.TextDecoder.abBytes_concat

theorem not_injective_concat_abBytes : ¬ Function.Injective (concat abBytes) :=
  Proofs.Formats.TextDecoder.not_injective_concat_abBytes

/-! ## Functors -/

/-- Concatenation: decode each symbol, then concatenate. -/
def concatFunctor (τ : Type) [Monoid τ] : Decoder τ ⥤ ListDecoder τ where
  obj X := ⟨X.Src, concat X.dec⟩
  map f := ⟨f.ren, fun l => (concat_map _ _ l).trans (concat_congr f.comm l)⟩

theorem concat_isHom [Monoid τ] (X : Decoder τ) : ListDecoder.IsHom τ ((concatFunctor τ).obj X) :=
  ⟨concat_nil X.dec, concat_append X.dec⟩

/-- Concatenation lands in the homomorphic sequence decoders. -/
def concatHomFunctor (τ : Type) [Monoid τ] : Decoder τ ⥤ ListHomDecoder τ :=
  (ListDecoder.IsHom τ).lift (concatFunctor τ) concat_isHom

/-- Sequence decoders as decoders on the free monoid. -/
def freeMonoidFunctor (τ : Type) : ListDecoder τ ⥤ MonDecoder τ where
  obj X := ⟨FreeMonoid X.Src, fun m => X.dec m.toList⟩
  map f := ⟨FreeMonoid.map f.ren, fun m => f.comm m.toList⟩

theorem freeMonoid_isHom [Monoid τ] (X : ListHomDecoder τ) :
    MonDecoder.IsHom τ ((freeMonoidFunctor τ).obj X.obj) :=
  ⟨X.2.1, fun m m' => X.2.2 m.toList m'.toList⟩

/-- The free-monoid functor between the homomorphism subcategories. -/
def freeMonoidHomFunctor (τ : Type) [Monoid τ] : ListHomDecoder τ ⥤ MonHomDecoder τ :=
  (MonDecoder.IsHom τ).lift ((ListDecoder.IsHom τ).ι ⋙ freeMonoidFunctor τ) freeMonoid_isHom

/-- The composite sends a symbol decoder to its free-monoid lift. -/
theorem concat_freeMonoid_obj_dec [Monoid τ] (X : Decoder τ) :
    ((concatFunctor τ ⋙ freeMonoidFunctor τ).obj X).dec = FreeMonoid.lift X.dec :=
  funext (concat_eq_lift X.dec)

/-- The composite sends a renaming to the induced free-monoid homomorphism. -/
theorem concat_freeMonoid_map_hom [Monoid τ] {X Y : Decoder τ} (f : X ⟶ Y) :
    ((concatFunctor τ ⋙ freeMonoidFunctor τ).map f).hom = FreeMonoid.map f.ren := rfl

end Silmaril.Formats.TextDecoder
