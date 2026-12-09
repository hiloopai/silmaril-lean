module

public import Silmaril.Formats.Alphabets.Core.Defs
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Infix
public import Batteries.Data.List.Lemmas
public import Mathlib.Data.List.Forall2

/-! Proofs for `Silmaril.Formats.Alphabets.Core.Thms`. -/

public section

namespace Silmaril.Proofs.Formats.Alphabets.Core

open Silmaril.Formats.Alphabets

/-! ## Search by position -/

/-- Searching the positions of an injective table finds exactly the preimage. -/
theorem find?_finRange_eq_some_iff {n : Nat} {α : Type} [DecidableEq α] {f : Fin n → α}
    (hf : Function.Injective f) {a : α} {i : Fin n} :
    (List.finRange n).find? (fun j => f j == a) = some i ↔ f i = a := by
  constructor
  · intro h
    simpa using List.find?_some h
  · intro h
    obtain ⟨j, hj⟩ : ∃ j, (List.finRange n).find? (fun j => f j == a) = some j := by
      apply Option.isSome_iff_exists.mp
      rw [List.find?_isSome]
      exact ⟨i, List.mem_finRange i, by simp [h]⟩
    have := List.find?_some hj
    simp only [beq_iff_eq] at this
    rw [hj, hf (this.trans h.symm)]

theorem find?_finRange_eq_none_iff {n : Nat} {α : Type} [DecidableEq α] {f : Fin n → α}
    {a : α} :
    (List.finRange n).find? (fun j => f j == a) = none ↔ ∀ i, f i ≠ a := by
  simp [List.find?_eq_none]

/-! ## Ordered alphabets -/

namespace Ordered

variable (A : Ordered)

theorem get_injective : Function.Injective A.get :=
  List.nodup_iff_injective_get.mp A.nodup

theorem index?_eq_some_iff {c : Char} {i : Fin A.size} : A.index? c = some i ↔ A.get i = c :=
  find?_finRange_eq_some_iff (get_injective A)

theorem mem_symbols_iff {c : Char} : c ∈ A.symbols ↔ ∃ i, A.get i = c := by
  rw [List.mem_iff_get]
  rfl

theorem index?_eq_none_iff {c : Char} : A.index? c = none ↔ c ∉ A.symbols := by
  rw [Ordered.index?, find?_finRange_eq_none_iff, mem_symbols_iff]
  simp

theorem decode?_eq_some_iff {s : String} {l : List (Fin A.size)} :
    A.decode? s = some l ↔ A.encode l = s := by
  rw [Ordered.decode?, Ordered.encode, ← String.toList_inj, String.toList_ofList,
    List.mapM_eq_some_iff_forall₂]
  generalize s.toList = cs
  induction cs generalizing l with
  | nil => cases l <;> simp
  | cons c cs ih =>
    cases l with
    | nil => simp
    | cons i l =>
      rw [List.forall₂_cons, ih, index?_eq_some_iff]
      simp only [List.map_cons, List.cons.injEq]

end Ordered

/-! ## Graphemic alphabets -/

namespace Graphemic

variable (A : Graphemic)

theorem get_injective : Function.Injective A.get :=
  List.nodup_iff_injective_get.mp A.nodup

theorem index?_eq_some_iff {s : String} {i : Fin A.size} :
    A.index? s = some i ↔ A.get i = s :=
  find?_finRange_eq_some_iff (get_injective A)

theorem get_ne_empty (i : Fin A.size) : A.get i ≠ "" := by
  have h := A.nonempty
  rw [List.all_eq_true] at h
  simpa using h (A.get i) (List.get_mem _ _)

private theorem foldl_longest_spec (cs : List Char) :
    ∀ (l : List (Fin A.size)) (best : Option (Fin A.size)),
      (∀ j, best = some j → (A.get j).toList <+: cs) →
      ∀ j, l.foldl (fun best i =>
          if (A.get i).toList.isPrefixOf cs then
            match best with
            | none => some i
            | some j => if (A.get j).length < (A.get i).length then some i else some j
          else best) best = some j → (A.get j).toList <+: cs := by
  intro l
  induction l with
  | nil => intro best hb j h; exact hb j h
  | cons i l ih =>
    intro best hb j h
    refine ih _ ?_ j h
    intro k hk
    by_cases hp : (A.get i).toList.isPrefixOf cs = true
    · have hi : (A.get i).toList <+: cs := List.isPrefixOf_iff_prefix.mp hp
      simp only [hp, ite_true] at hk
      cases best with
      | none => cases hk; exact hi
      | some j' =>
        by_cases hlt : (A.get j').length < (A.get i).length
        · simp only [hlt, ite_true, Option.some.injEq] at hk
          subst hk; exact hi
        · simp only [hlt, ite_false, Option.some.injEq] at hk
          subst hk; exact hb _ rfl
    · simp only [hp] at hk
      exact hb k (by simpa using hk)

theorem longest?_prefix {cs : List Char} {i : Fin A.size} (h : A.longest? cs = some i) :
    (A.get i).toList <+: cs :=
  foldl_longest_spec A cs _ none (by simp) i h

theorem segmentAux_sound :
    ∀ (fuel : Nat) (cs : List Char) (l : List (Fin A.size)),
      A.segmentAux fuel cs = some l → l.flatMap (fun i => (A.get i).toList) = cs
  | _, [], l, h => by
    simp only [Graphemic.segmentAux, Option.some.injEq] at h
    subst h; rfl
  | 0, _ :: _, _, h => by simp [Graphemic.segmentAux] at h
  | fuel + 1, c :: cs, l, h => by
    simp only [Graphemic.segmentAux, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨i, hi, rest, hrest, rfl⟩ := h
    have hp := longest?_prefix A hi
    have ih := segmentAux_sound fuel _ rest hrest
    rw [List.flatMap_cons, ih]
    obtain ⟨t, ht⟩ := hp
    rw [← ht, ← String.length_toList, List.drop_left]

end Graphemic

end Silmaril.Proofs.Formats.Alphabets.Core
