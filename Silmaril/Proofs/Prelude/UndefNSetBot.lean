module

public import Silmaril.Prelude.UndefNSetBot.Defs
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Order.Hom.Basic
import Silmaril.Prelude.NSet.Thms

/-! Proofs for `Silmaril.Prelude.UndefNSetBot.Thms`. -/

public section

namespace Silmaril.Proofs.Prelude.UndefNSetBot

open Silmaril Silmaril.UndefNSetBot

universe u

variable {α : Type u}

/-- The meet of two ordinary sets, by cases on the partial intersection. -/
theorem inf_defined (s t : NSet' α) :
    (defined s).inf (defined t) = (s.inter? t).elim undef defined := rfl

theorem le_sup_left (x y : UndefNSetBot α) : x ≤ x.sup y := by
  rcases x with s | _ <;> rcases y with t | _
  exacts [NSet'.le_iff.mpr Set.subset_union_left, le_refl (α := NSet' α) s, trivial, trivial]

theorem le_sup_right (x y : UndefNSetBot α) : y ≤ x.sup y := by
  rcases x with s | _ <;> rcases y with t | _
  exacts [NSet'.le_iff.mpr Set.subset_union_right, trivial, le_refl (α := NSet' α) t, trivial]

theorem sup_le {x y z : UndefNSetBot α} (h₁ : x ≤ z) (h₂ : y ≤ z) : x.sup y ≤ z := by
  rcases x with s | _ <;> rcases y with t | _ <;> rcases z with u | _
  · exact NSet'.le_iff.mpr (Set.union_subset (NSet'.le_iff.mp h₁) (NSet'.le_iff.mp h₂))
  all_goals first | exact h₁ | exact h₂

theorem inf_le_left (x y : UndefNSetBot α) : x.inf y ≤ x := by
  rcases x with s | _ <;> rcases y with t | _
  · rw [inf_defined]
    cases h : s.inter? t with
    | none => trivial
    | some u => exact (NSet'.isGLB_of_inter?_eq_some h).1 (Set.mem_insert s {t})
  all_goals trivial

theorem inf_le_right (x y : UndefNSetBot α) : x.inf y ≤ y := by
  rcases x with s | _ <;> rcases y with t | _
  · rw [inf_defined]
    cases h : s.inter? t with
    | none => trivial
    | some u => exact (NSet'.isGLB_of_inter?_eq_some h).1 (Set.mem_insert_of_mem s rfl)
  all_goals trivial

theorem le_inf {x y z : UndefNSetBot α} (h₁ : x ≤ y) (h₂ : x ≤ z) : x ≤ y.inf z := by
  rcases x with u | _
  · rcases y with s | _
    · rcases z with t | _
      · rw [inf_defined]
        cases h : s.inter? t with
        | none =>
          obtain ⟨hα, he⟩ := NSet'.inter?_eq_none_iff.mp h
          obtain ⟨a, ha⟩ := u.admissible hα
          exact (he ▸ ⟨NSet'.le_iff.mp h₁ ha, NSet'.le_iff.mp h₂ ha⟩ : a ∈ (∅ : Set α)).elim
        | some w =>
          refine (NSet'.isGLB_of_inter?_eq_some h).2 fun v hv => ?_
          rcases hv with rfl | rfl
          exacts [h₁, h₂]
      · exact (h₂ : False).elim
    · exact (h₁ : False).elim
  · trivial

/-- The meet of two ordinary sets is ordinary exactly when their intersection is admissible. -/
theorem inf_defined_eq_defined_iff {s t u : NSet' α} :
    (defined s).inf (defined t) = defined u ↔ (u : Set α) = (s : Set α) ∩ t := by
  rw [inf_defined, ← NSet'.inter?_eq_some_iff]
  cases s.inter? t with
  | none => exact iff_of_false nofun nofun
  | some w => exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩

theorem inf_defined_eq_undef_iff {s t : NSet' α} :
    (defined s).inf (defined t) = undef ↔ Nonempty α ∧ (s : Set α) ∩ t = ∅ := by
  rw [inf_defined, ← NSet'.inter?_eq_none_iff]
  cases s.inter? t with
  | none => exact iff_of_true rfl rfl
  | some w => exact iff_of_false nofun nofun

theorem toSet_eq_empty_iff [Nonempty α] {x : UndefNSetBot α} : x.toSet = ∅ ↔ x = undef := by
  cases x with
  | defined s => exact iff_of_false (s.nonempty.ne_empty) nofun
  | undef => exact iff_of_true rfl rfl

theorem ofSet_toSet [Nonempty α] (x : UndefNSetBot α) : ofSet x.toSet = x := by
  cases x with
  | defined s => exact dite_eq_left s.nonempty
  | undef => simp [toSet, ofSet]

theorem toSet_ofSet [Nonempty α] (s : Set α) : (ofSet s).toSet = s := by
  by_cases h : s.Nonempty
  · simp [ofSet, h, toSet]
  · simp [ofSet, toSet, Set.not_nonempty_iff_eq_empty.mp h]

theorem toSet_le_toSet [Nonempty α] {x y : UndefNSetBot α} : x.toSet ⊆ y.toSet ↔ x ≤ y := by
  cases x with
  | undef => exact iff_of_true (Set.empty_subset _) trivial
  | defined s =>
    cases y with
    | defined t => exact NSet'.le_iff.symm
    | undef =>
      exact iff_of_false (fun h => Set.not_nonempty_empty (s.nonempty.mono h)) fun h => (h : False)

theorem eq_undef_or_eq_full [IsEmpty α] (x : UndefNSetBot α) : x = undef ∨ x = full := by
  cases x with
  | defined s => exact .inr (congrArg defined (NSet'.eq_univ_of_isEmpty s))
  | undef => exact .inl rfl

theorem toBool_le_toBool [IsEmpty α] {x y : UndefNSetBot α} : x.toBool ≤ y.toBool ↔ x ≤ y := by
  rcases eq_undef_or_eq_full x with rfl | rfl <;> rcases eq_undef_or_eq_full y with rfl | rfl
  exacts [iff_of_true le_rfl trivial, iff_of_true (show false ≤ true by decide) trivial,
    iff_of_false (show ¬ true ≤ false by decide) fun h => (h : False),
    iff_of_true le_rfl (le_refl (α := NSet' α) _)]

theorem ofBool_toBool [IsEmpty α] (x : UndefNSetBot α) : ofBool x.toBool = x := by
  rcases eq_undef_or_eq_full x with rfl | rfl <;> rfl

theorem toSet_sup (x y : UndefNSetBot α) : (x.sup y).toSet = x.toSet ∪ y.toSet := by
  rcases x with s | _ <;> rcases y with t | _
  exacts [rfl, (Set.union_empty _).symm, (Set.empty_union _).symm, (Set.union_empty _).symm]

theorem toSet_inf [Nonempty α] (x y : UndefNSetBot α) :
    (x.inf y).toSet = x.toSet ∩ y.toSet := by
  rcases x with s | _ <;> rcases y with t | _
  · rw [inf_defined]
    cases h : s.inter? t with
    | none => exact (NSet'.inter?_eq_none_iff.mp h).2.symm
    | some u => exact NSet'.inter?_eq_some_iff.mp h
  exacts [(Set.inter_empty _).symm, (Set.empty_inter _).symm, (Set.inter_empty _).symm]

theorem toBool_sup (x y : UndefNSetBot α) : (x.sup y).toBool = (x.toBool || y.toBool) := by
  rcases x with s | _ <;> rcases y with t | _ <;> rfl

theorem toBool_inf [IsEmpty α] (x y : UndefNSetBot α) :
    (x.inf y).toBool = (x.toBool && y.toBool) := by
  rcases x with s | _ <;> rcases y with t | _
  · rw [inf_defined]
    cases h : s.inter? t with
    | none => exact absurd (NSet'.inter?_eq_none_iff.mp h).1 (not_nonempty_iff.mpr ‹_›)
    | some u => rfl
  all_goals rfl

theorem le_sup_inf (x y z : UndefNSetBot α) : (x.sup y).inf (x.sup z) ≤ x.sup (y.inf z) := by
  rcases isEmpty_or_nonempty α with hα | hα
  · refine toBool_le_toBool.mp ?_
    rw [toBool_inf, toBool_sup, toBool_sup, toBool_sup, toBool_inf]
    cases x.toBool <;> cases y.toBool <;> cases z.toBool <;> decide
  · refine toSet_le_toSet.mp ?_
    rw [toSet_inf, toSet_sup, toSet_sup, toSet_sup, toSet_inf, Set.union_inter_distrib_left]

theorem freeze_monotone_iff :
    Monotone (UndefNSetBot.freeze : UndefNSetBot α → NSet' α) ↔ Subsingleton α := by
  refine ⟨fun h => ⟨fun a b => ?_⟩, fun _ x y hxy => ?_⟩
  · have := NSet'.le_iff.mp (h (show undef ≤ defined (NSet'.singleton a) from trivial))
      (Set.mem_univ b)
    exact (Set.mem_singleton_iff.mp this).symm
  · refine NSet'.le_iff.mpr fun a _ => ?_
    rcases y with t | _
    · obtain ⟨b, hb⟩ := t.admissible ⟨a⟩
      exact Subsingleton.elim b a ▸ hb
    · exact Set.mem_univ a

theorem freeze_monotoneOn :
    MonotoneOn (UndefNSetBot.freeze : UndefNSetBot α → NSet' α) {x | x ≠ undef} := by
  rintro (s | _) hs (t | _) ht h
  · exact h
  all_goals exact absurd rfl ‹_›

end Silmaril.Proofs.Prelude.UndefNSetBot
