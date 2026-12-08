module

public import Silmaril.Formats.Compression.Lossless.Order.Defs
public import Mathlib.Order.GaloisConnection.Defs

public section

namespace Silmaril.Proofs.Formats.Compression.Lossless.Order

universe u

variable {α : Type u}

open Silmaril.Formats.Compression.Lossless

variable {K : Type}

theorem ext_le_iff {e f : Rel α} : e.le f ↔ e ≤ f := Iff.rfl

theorem union_eq_sup (e f : Rel α) : e.union f = e ⊔ f := rfl

theorem inter_eq_inf (e f : Rel α) : e.inter f = e ⊓ f := rfl

theorem empty_eq_bot : (Rel.empty : Rel α) = ⊥ := rfl

theorem withBot_le_iff (a b : WithBot (Rel α)) :
    a ≤ b ↔ ∀ e, a = some e → ∃ f, b = some f ∧ e ≤ f := by
  match a, b with
  | none, _ =>
    refine ⟨fun _ e h => absurd h (by simp), fun _ => bot_le⟩
  | some e, none =>
    refine ⟨fun h => by exact absurd h (WithBot.not_coe_le_bot e), fun h => ?_⟩
    obtain ⟨f, hf, _⟩ := h e rfl
    cases hf
  | some e, some f =>
    refine ⟨fun h e' he' => ?_, fun h => ?_⟩
    · cases he'; exact ⟨f, rfl, WithBot.coe_le_coe.mp h⟩
    · obtain ⟨f', hf', le⟩ := h e rfl
      cases hf'; exact WithBot.coe_le_coe.mpr le

theorem table_le_iff {t u : Table α K} : t.le u ↔ t.toPMap ≤ u.toPMap := by
  constructor
  · intro h k
    exact (withBot_le_iff (t.bindings k) (u.bindings k)).mpr fun e he => h k e he
  · intro h k e he
    exact (withBot_le_iff (t.bindings k) (u.bindings k)).mp (h k) e he

theorem toPMap_join (t u : Table α K) : (t.join u).toPMap = t.toPMap ⊔ u.toPMap := by
  funext k
  rw [Pi.sup_apply]
  unfold Table.toPMap
  cases ht : t.bindings k <;> cases hu : u.bindings k <;>
    simp [Table.join, Table.lookup, ht, hu, WithBot.none_eq_bot, WithBot.some_eq_coe, ← WithBot.coe_sup,
      union_eq_sup]

theorem toPMap_meet (t u : Table α K) : (t.meet u).toPMap = t.toPMap ⊓ u.toPMap := by
  funext k
  rw [Pi.inf_apply]
  unfold Table.toPMap
  cases ht : t.bindings k <;> cases hu : u.bindings k <;>
    simp [Table.meet, Table.lookup, ht, hu, WithBot.none_eq_bot, WithBot.some_eq_coe, ← WithBot.coe_inf,
      inter_eq_inf]

theorem missing_lt_empty : (⊥ : WithBot (Rel α)) < ((⊥ : Rel α) : WithBot (Rel α)) :=
  WithBot.bot_lt_coe _

open Classical in
theorem no_top (infinite : ∀ l : List K, ∃ k, k ∉ l) : ¬ ∃ top : Table α K, ∀ t : Table α K, t.le top := by
  rintro ⟨top, above⟩
  obtain ⟨k, missing⟩ := infinite top.support
  let single : Table α K :=
    ⟨fun j => if j = k then some ⊥ else none, [k], fun j h => by
      by_cases same : j = k
      · simp [same]
      · simp [same] at h⟩
  obtain ⟨f, found, _⟩ := above single k ⊥ (by simp [Table.lookup, single])
  exact missing (top.supported k (by simp [Table.lookup] at found; simp [found]))

section Register

variable {S : Type} [DecidableEq K] {emb : S → K} {elems : List S}

theorem lookup_register (injective : Function.Injective emb) {s : S} (mem : s ∈ elems)
    (F : Family α S) : (register emb elems F).lookup (emb s) = some (F s) := by
  simp only [Table.lookup, register]
  split
  · rename_i s' found
    have same := List.find?_some found
    simp at same
    rw [injective same]
  · rename_i none
    have := List.find?_eq_none.mp none s mem
    simp at this

theorem register_toPMap_join (F G : Family α S) :
    ((register emb elems F).join (register emb elems G)).toPMap = (register emb elems (F ⊔ G)).toPMap := by
  funext k
  simp only [Table.toPMap, Table.join, Table.lookup, register]
  cases h : elems.find? (fun s => emb s == k) <;> simp [union_eq_sup] <;> rfl

theorem register_toPMap_meet (F G : Family α S) :
    ((register emb elems F).meet (register emb elems G)).toPMap = (register emb elems (F ⊓ G)).toPMap := by
  funext k
  simp only [Table.toPMap, Table.meet, Table.lookup, register]
  cases h : elems.find? (fun s => emb s == k) <;> simp [inter_eq_inf] <;> rfl

theorem register_le_iff (injective : Function.Injective emb) (complete : ∀ s, s ∈ elems)
    {F G : Family α S} : (register emb elems F).le (register emb elems G) ↔ F ≤ G := by
  constructor
  · intro h s
    obtain ⟨g, found, le⟩ := h (emb s) (F s) (lookup_register injective (complete s) F)
    rw [lookup_register injective (complete s) G] at found
    cases found
    exact le
  · intro h k e found
    simp only [Table.lookup, register] at found ⊢
    split at found
    · rename_i s _
      cases found
      exact ⟨G s, rfl, h s⟩
    · cases found

theorem register_bottom_bound (injective : Function.Injective emb) {s : S} (mem : s ∈ elems)
    {F : Family α S} (bottom : F s = ⊥) :
    (register emb elems F).lookup (emb s) = some ⊥ := by
  rw [lookup_register injective mem, bottom]

end Register

theorem fill_le_iff {P : PMap α K} {t : Family α K} : fill P ≤ t ↔ P ≤ fullyPresent t := by
  constructor
  · intro h k
    have hk := h k
    unfold fill at hk
    unfold fullyPresent
    cases hP : P k with
    | bot => exact bot_le
    | coe e => rw [hP] at hk; exact WithBot.coe_le_coe.mpr hk
  · intro h k
    have hk := h k
    unfold fill
    unfold fullyPresent at hk
    cases hP : P k with
    | bot => exact bot_le
    | coe e => rw [hP] at hk; exact WithBot.coe_le_coe.mp hk

theorem gc_fill_fullyPresent : GaloisConnection (fill (α := α) (K := K)) fullyPresent :=
  fun _ _ => fill_le_iff

open Classical in
theorem pruneBottom_le_iff {t : Family α K} {P : PMap α K} : pruneBottom t ≤ P ↔ t ≤ fill P := by
  constructor
  · intro h k
    have hk := h k
    unfold pruneBottom at hk
    unfold fill
    by_cases bottom : t k = ⊥
    · rw [bottom]; exact bot_le
    · simp only [bottom, ↓reduceIte] at hk
      cases hP : P k with
      | bot => rw [hP] at hk; exact absurd hk (by simp)
      | coe e => rw [hP] at hk; exact WithBot.coe_le_coe.mp hk
  · intro h k
    have hk := h k
    unfold pruneBottom
    unfold fill at hk
    by_cases bottom : t k = ⊥
    · simp [bottom]
    · simp only [bottom, ↓reduceIte]
      cases hP : P k with
      | bot =>
        rw [hP] at hk
        exact absurd (le_bot_iff.mp hk) bottom
      | coe e => rw [hP] at hk; exact WithBot.coe_le_coe.mpr hk

theorem gc_pruneBottom_fill : GaloisConnection (pruneBottom (α := α) (K := K)) fill :=
  fun _ _ => pruneBottom_le_iff

theorem fill_fullyPresent (t : Family α K) : fill (fullyPresent t) = t := rfl

open Classical in
theorem fill_pruneBottom (t : Family α K) : fill (pruneBottom t) = t := by
  funext k
  unfold fill pruneBottom
  by_cases bottom : t k = ⊥
  · simp only [bottom, ↓reduceIte]; rfl
  · simp only [bottom, ↓reduceIte]; rfl

theorem fullyPresent_le_iff {t u : Family α K} : fullyPresent t ≤ fullyPresent u ↔ t ≤ u := by
  constructor
  · intro h k; exact WithBot.coe_le_coe.mp (h k)
  · intro h k; exact WithBot.coe_le_coe.mpr (h k)

theorem fill_identifies_bottom :
    fill (fun _ : K => (⊥ : WithBot (Rel α))) = fill (fun _ : K => ((⊥ : Rel α) : WithBot (Rel α))) :=
  rfl

theorem missing_ne_empty (k : K) :
    (fun _ : K => (⊥ : WithBot (Rel α))) k ≠ (fun _ : K => ((⊥ : Rel α) : WithBot (Rel α))) k :=
  ne_of_lt missing_lt_empty

theorem table_pruneBottom_le_iff {t : Family α K} {support : List K} {finite : FiniteNonbottom t support}
    {P : Table α K} : (Table.pruneBottom t support finite).le P ↔ t ≤ fill P.toPMap := by
  rw [table_le_iff]
  exact pruneBottom_le_iff

end Silmaril.Proofs.Formats.Compression.Lossless.Order
