module

public import Silmaril.Prelude.PointerMeta.ShapeThms
import Silmaril.Proofs.Prelude.PointerMeta.Paths

/-! # Declaration order and exact membership across stored alternatives -/

public section
namespace Silmaril.PointerMeta

open CReflect

variable (T : Type) [HasShape T] [c : Children T] [o : Overrides T]
variable (p : Info → Bool) (x : Path T)

@[simp] theorem mem_paths :
    x ∈ paths T p ↔ c.policy.storesPayload ∧ p (o.info x.1 x.2) :=
  Proofs.Prelude.PointerMeta.mem_paths T p x

theorem paths_ordered : (paths T p).Pairwise (Path.Before T) :=
  Proofs.Prelude.PointerMeta.ordered T p

theorem paths_nodup : (paths T p).Nodup :=
  (paths_ordered T p).imp fun h e => by cases e; simp [Path.Before] at h

@[simp] theorem mem_directPaths :
    x ∈ directPaths T ↔ c.policy.storesPayload ∧ o.info x.1 x.2 = .direct := by
  simp [directPaths]

@[simp] theorem mem_indirectPaths :
    x ∈ indirectPaths T ↔ c.policy.storesPayload ∧ o.info x.1 x.2 = .indirect := by
  simp [indirectPaths]

@[simp] theorem mem_eitherPaths :
    x ∈ eitherPaths T ↔ x ∈ directPaths T ∨ x ∈ indirectPaths T := by
  simp [eitherPaths, and_or_left]

@[simp] theorem mem_unknownPaths :
    x ∈ unknownPaths T ↔ c.policy.storesPayload ∧ o.info x.1 x.2 = .unknown := by
  simp [unknownPaths]

theorem paths_empty_iff :
    paths T p = [] ↔ (c.policy.storesPayload → ∀ v i, ¬p (o.info v i)) := by
  simp only [List.eq_nil_iff_forall_not_mem, mem_paths]
  exact ⟨fun h hp v i hi => h ⟨v, i⟩ ⟨hp, hi⟩, fun h x hx => h hx.1 x.1 x.2 hx.2⟩

@[simp] theorem mem_classifiedPaths (kind : Info) :
    (x, kind) ∈ classifiedPaths T ↔ c.policy.storesPayload ∧
      kind.hasPointer ∧ o.info x.1 x.2 = kind := by
  simp [classifiedPaths, eitherPaths, List.mem_map, and_assoc]; grind

theorem classifiedPaths_positions : (classifiedPaths T).map Prod.fst = eitherPaths T := by
  simp [classifiedPaths, List.map_map, Function.comp_def]

theorem stored_free_iff_paths [ArmInfo T] :
    stored T = .free ↔ c.policy.tagInfo = .free ∧ eitherPaths T = [] ∧ unknownPaths T = [] ∧ NominalFree T := by
  cases h : c.policy <;>
    first | rw [stored_payloads_free T h] | rw [stored_tagged_free T _ h] | rw [stored_tagOnly T _ h]
  all_goals simp [h, Policy.tagInfo, Policy.storesPayload, eitherPaths, unknownPaths,
    paths_empty_iff, Info.free_iff, forall_and, and_assoc, NominalFree, nominal?]

end Silmaril.PointerMeta
