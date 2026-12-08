module

public import Silmaril.Formats.TextDecoder.String.Defs

/-! Proofs for `Silmaril.Formats.TextDecoder.String.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Formats.TextDecoder

open Silmaril.Formats.TextDecoder

variable {α σ τ : Type}

/-! ## Concatenation is a homomorphism -/

theorem concat_nil [Monoid τ] (d : α → τ) : concat d [] = 1 := rfl

theorem concat_append [Monoid τ] (d : α → τ) (l l' : List α) :
    concat d (l ++ l') = concat d l * concat d l' := by
  simp [concat, List.map_append, List.prod_append]

theorem concat_singleton [Monoid τ] (d : α → τ) (a : α) : concat d [a] = d a := by
  simp [concat]

theorem concat_map [Monoid τ] {β : Type} (d : β → τ) (r : α → β) (l : List α) :
    concat d (l.map r) = concat (d ∘ r) l := by
  simp [concat, List.map_map]

theorem concat_congr [Monoid τ] {d e : α → τ} (h : ∀ a, d a = e a) (l : List α) :
    concat d l = concat e l := by
  rw [show d = e from funext h]

/-- A homomorphic sequence decoder is the concatenation of its singleton values. -/
theorem eq_concat_of_isHom [Monoid τ] {D : List α → τ} (h0 : D [] = 1)
    (hm : ∀ l l', D (l ++ l') = D l * D l') (l : List α) : D l = concat (fun a => D [a]) l := by
  induction l with
  | nil => exact h0
  | cons a t ih =>
    rw [show a :: t = [a] ++ t from rfl, hm, ih, concat_append, concat_singleton]

theorem concat_eq_lift [Monoid τ] (d : α → τ) (m : FreeMonoid α) :
    concat d m.toList = FreeMonoid.lift d m := by
  rw [FreeMonoid.lift_apply]
  rfl

/-! ## Injectivity -/

theorem injective_of_concat_injective [Monoid τ] {d : α → τ}
    (h : Function.Injective (concat d)) : Function.Injective d := by
  intro a b hab
  have := @h [a] [b] (by rw [concat_singleton, concat_singleton, hab])
  exact List.singleton_injective this

/-- The word version of concatenation. -/
theorem toList_concat (d : α → FreeMonoid σ) (l : List α) :
    (concat d l).toList = (l.map fun a => (d a).toList).flatten := by
  rw [concat, FreeMonoid.toList_prod, List.map_map]
  rfl

theorem flatten_injective_of_prefixFree {d : α → List σ} (hne : ∀ a, d a ≠ [])
    (hp : PrefixFree d) : Function.Injective (fun l : List α => (l.map d).flatten) := by
  intro l
  induction l with
  | nil =>
    intro l' h
    cases l' with
    | nil => rfl
    | cons b t =>
      simp only [List.map_nil, List.flatten_nil, List.map_cons, List.flatten_cons] at h
      exact absurd (List.append_eq_nil_iff.mp h.symm).1 (hne b)
  | cons a t ih =>
    intro l' h
    cases l' with
    | nil =>
      simp only [List.map_nil, List.flatten_nil, List.map_cons, List.flatten_cons] at h
      exact absurd (List.append_eq_nil_iff.mp h).1 (hne a)
    | cons b t' =>
      simp only [List.map_cons, List.flatten_cons] at h
      have hab : a = b := by
        rcases List.append_eq_append_iff.mp h with ⟨a', hb, -⟩ | ⟨c', ha, -⟩
        · exact hp a b ⟨a', hb.symm⟩
        · exact (hp b a ⟨c', ha.symm⟩).symm
      subst hab
      rw [ih (List.append_cancel_left h)]

theorem concat_injective_of_prefixFree {d : α → FreeMonoid σ}
    (hne : ∀ a, (d a).toList ≠ []) (hp : PrefixFree fun a => (d a).toList) :
    Function.Injective (concat d) := by
  intro l l' h
  have h' := congrArg FreeMonoid.toList h
  rw [toList_concat, toList_concat] at h'
  exact flatten_injective_of_prefixFree hne hp h'

theorem prefixFree_of_length {d : α → List σ} {k : ℕ} (hlen : ∀ a, (d a).length = k)
    (hinj : Function.Injective d) : PrefixFree d := by
  intro a b h
  exact hinj (h.eq_of_length (by rw [hlen, hlen]))

theorem prefixFree_singleton {c : α → σ} (hc : Function.Injective c) :
    PrefixFree fun a => [c a] :=
  prefixFree_of_length (k := 1) (fun _ => rfl) (fun _ _ h => hc (List.singleton_injective h))

/-! ## Strings -/

theorem toList_mul (s t : String) : (s * t).toList = s.toList ++ t.toList :=
  String.toList_append

theorem toList_one : (1 : String).toList = [] := String.toList_empty

theorem toList_concat_string (d : α → String) (l : List α) :
    (concat d l).toList = (l.map fun a => (d a).toList).flatten := by
  induction l with
  | nil => exact toList_one
  | cons a t ih =>
    rw [show a :: t = [a] ++ t from rfl, concat_append, toList_mul, ih, concat_singleton]
    simp

theorem concat_injective_string_of_prefixFree {d : α → String}
    (hne : ∀ a, (d a).toList ≠ []) (hp : PrefixFree fun a => (d a).toList) :
    Function.Injective (concat d) := by
  intro l l' h
  have h' := congrArg String.toList h
  rw [toList_concat_string, toList_concat_string] at h'
  exact flatten_injective_of_prefixFree hne hp h'

/-- Concatenating an injective character decoder (one-character codewords)
is injective. -/
theorem concat_injective_of_char {c : α → Char} (hc : Function.Injective c) :
    Function.Injective (concat fun a => String.singleton (c a)) :=
  concat_injective_string_of_prefixFree (fun a => by simp)
    (by
      have := prefixFree_singleton hc
      intro a b h
      exact this a b (by simpa using h))

theorem abCode_injective : Function.Injective abCode := by
  unfold Function.Injective
  decide

theorem abCode_concat : concat abCode [0, 1] = concat abCode [2] := by decide

theorem not_injective_concat_abCode : ¬ Function.Injective (concat abCode) := fun h =>
  absurd (h abCode_concat) (by decide)

theorem abBytes_injective : Function.Injective abBytes := by
  apply Function.Injective.of_comp (f := FreeMonoid.toList)
  unfold Function.Injective
  decide

theorem abBytes_concat : concat abBytes [0, 1] = concat abBytes [2] := rfl

theorem not_injective_concat_abBytes : ¬ Function.Injective (concat abBytes) := fun h =>
  absurd (h abBytes_concat) (by decide)

end Silmaril.Proofs.Formats.TextDecoder
