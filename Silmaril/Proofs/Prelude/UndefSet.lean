module

public import Silmaril.Prelude.UndefSet.Defs
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Order.Bounds.Defs
import Silmaril.Prelude.NSet.Thms

/-! Proofs for `Silmaril.Prelude.UndefSet.Thms`. -/

public section

namespace Silmaril.Proofs.Prelude.UndefSet

open Silmaril

universe u v

variable {α : Type u} {β : Type v}

theorem undef_toUndefNSet_injective : Function.Injective (Undef.toUndefNSet : Undef α → _) := by
  rintro (a | _) (b | _) h <;> simp only [Undef.toUndefNSet, reduceCtorEq] at h
  · have : ((NSet'.singleton a : NSet' α) : Set α) = NSet'.singleton b := by
      injection h with h; rw [h]
    simpa using this
  · rfl

theorem undef_toUndefSet_injective : Function.Injective (Undef.toUndefSet : Undef α → _) := by
  rintro (a | _) (b | _) h <;> simp_all [Undef.toUndefSet]

theorem toUndefSet_injective : Function.Injective (UndefNSet.toUndefSet : UndefNSet α → _) := by
  rintro (s | _) (t | _) h <;> simp only [UndefNSet.toUndefSet, reduceCtorEq] at h
  · injection h with h
    rw [SetLike.coe_injective h]
  · rfl

theorem toUndefSet_le_toUndefSet {x y : UndefNSet α} :
    x.toUndefSet ≤ y.toUndefSet ↔ x ≤ y := by
  cases x <;> cases y
  · exact NSet'.le_iff.symm
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl

theorem undefSet_freeze_mono : Monotone (UndefSet.freeze : UndefSet α → Set α) := by
  rintro (s | _) (t | _) h
  · exact h
  · exact Set.subset_univ s
  · exact (h : False).elim
  · exact le_rfl

theorem undefNSet_freeze_mono : Monotone (UndefNSet.freeze : UndefNSet α → NSet' α) := by
  rintro (s | _) (t | _) h
  · exact h
  · exact le_top
  · exact (h : False).elim
  · exact le_rfl

theorem undefSet_freeze_map_of_surjective {f : α → β} (hf : Function.Surjective f)
    (x : UndefSet α) : (x.map f).freeze = f '' x.freeze := by
  cases x
  · rfl
  · exact (Set.image_univ_of_surjective hf).symm

theorem undefSet_freeze_map_iff (f : α → β) :
    (∀ x : UndefSet α, (x.map f).freeze = f '' x.freeze) ↔ Function.Surjective f := by
  refine ⟨fun h => ?_, fun hf => undefSet_freeze_map_of_surjective hf⟩
  have := h UndefSet.undef
  simp only [UndefSet.map, UndefSet.freeze, Set.image_univ] at this
  exact Set.range_eq_univ.mp this.symm

theorem not_exists_lowerBound {s t : NSet' α} (hs : (s : Set α).Nonempty)
    (hd : Disjoint (s : Set α) t) :
    ¬ ∃ z : UndefNSet α, z ≤ .defined s ∧ z ≤ .defined t := by
  rintro ⟨(u | _), h₁, h₂⟩
  · have : Nonempty α := hs.elim fun a _ => ⟨a⟩
    exact NSet'.no_lowerBound hd ⟨u, h₁, h₂⟩
  · exact (h₁ : False)

theorem no_inf [Nontrivial α] :
    ¬ ∃ m : UndefNSet α → UndefNSet α → UndefNSet α, ∀ x y, m x y ≤ x ∧ m x y ≤ y := by
  rintro ⟨m, hm⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  exact not_exists_lowerBound (s := NSet'.singleton a) (t := NSet'.singleton b)
    (Set.singleton_nonempty a) (Set.disjoint_singleton.mpr hab) ⟨_, hm _ _⟩

theorem inter?_isGLB {x y z : UndefNSet α} (h : x.inter? y = some z) : IsGLB {x, y} z := by
  rcases x with s | _ <;> rcases y with t | _
  · simp only [UndefNSet.inter?, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, rfl⟩ := h
    have hg := NSet'.isGLB_of_inter?_eq_some hu
    refine ⟨?_, fun v hv => ?_⟩
    · rintro w (rfl | rfl)
      · exact hg.1 (Set.mem_insert _ _)
      · exact hg.1 (Set.mem_insert_of_mem _ rfl)
    · rcases v with w | _
      · exact hg.2 fun r hr => by
          rcases hr with rfl | rfl
          · exact hv (Set.mem_insert _ _)
          · exact hv (Set.mem_insert_of_mem _ rfl)
      · exact (hv (Set.mem_insert _ _) : False).elim
  all_goals
    simp only [UndefNSet.inter?, Option.some.injEq] at h
    subst h
    refine ⟨?_, fun v hv => ?_⟩
    · rintro w (rfl | rfl) <;> first | exact le_rfl | exact le_top
    · first | exact hv (Set.mem_insert _ _) | exact hv (Set.mem_insert_of_mem _ rfl)

theorem inter?_eq_none_iff {x y : UndefNSet α} :
    x.inter? y = none ↔ ¬ ∃ z, z ≤ x ∧ z ≤ y := by
  constructor
  · intro h ⟨z, hx, hy⟩
    rcases x with s | _ <;> rcases y with t | _ <;>
      simp only [UndefNSet.inter?, reduceCtorEq, Option.map_eq_none_iff] at h
    rcases z with u | _
    · obtain ⟨hα, he⟩ := NSet'.inter?_eq_none_iff.mp h
      obtain ⟨a, ha⟩ := (NSet'.exists_lowerBound_iff s t).mp ⟨u, hx, hy⟩ hα
      exact he.subset ha
    · exact (hx : False)
  · intro h
    match hxy : x.inter? y with
    | none => rfl
    | some z => exact (h ⟨z, (inter?_isGLB hxy).1 (Set.mem_insert _ _),
        (inter?_isGLB hxy).1 (Set.mem_insert_of_mem _ rfl)⟩).elim

end Silmaril.Proofs.Prelude.UndefSet
