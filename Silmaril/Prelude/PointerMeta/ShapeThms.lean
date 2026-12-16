module

public import Silmaril.Prelude.PointerMeta.Shape
public import Silmaril.Prelude.PointerMeta.Thms

/-! # Transfer between typed positions and finite declaration indices -/

public section
namespace Silmaril.PointerMeta

open CReflect

variable (s : Slots) (fs : Fields s.count) (p : Info → Bool)

@[simp] theorem mem_positions (i : s.Index) :
    i ∈ positions s fs p ↔ p (fs.info (s.toFin i)) := by
  simp only [positions, List.mem_map, Fields.mem_indices]
  exact ⟨fun ⟨j, h, e⟩ => by rw [← e, s.to_from]; exact h,
    fun h => ⟨_, h, s.from_to i⟩⟩

theorem positions_ordered :
    (positions s fs p).Pairwise (fun i j => s.toFin i < s.toFin j) := by
  simp only [positions, List.pairwise_map, s.to_from]
  exact fs.indices_ordered p

theorem positions_nodup : (positions s fs p).Nodup :=
  (positions_ordered s fs p).imp fun h e => (Fin.ne_of_lt h) (congrArg s.toFin e)

variable (T : Type) [HasShape T] [c : Children T] [o : Overrides T]
variable (v : (shapeOf T).variants.Index) (i : ((shapeOf T).fields v).Index)

@[simp] theorem mem_select : i ∈ select T v p ↔ p (o.info v i) := by
  simp [select, fields, Slots.from_to]

@[simp] theorem mem_direct : i ∈ direct T v ↔ o.info v i = .direct := by simp [direct]
@[simp] theorem mem_indirect : i ∈ indirect T v ↔ o.info v i = .indirect := by simp [indirect]
@[simp] theorem mem_unknown : i ∈ unknown T v ↔ o.info v i = .unknown := by simp [unknown]
@[simp] theorem mem_either : i ∈ either T v ↔ i ∈ direct T v ∨ i ∈ indirect T v := by simp [either]

theorem known_eq (h : (c.child v i).info ≠ .unknown) :
    o.info v i = (c.child v i).info := (o.refines v i).eq_of_known h

theorem fields_free_iff : (fields T v).summary = .free ↔ ∀ j, o.info v j = .free := by
  rw [Fields.summary_free_iff]
  exact ⟨fun h j => by simpa [fields, Slots.from_to] using h (((shapeOf T).fields v).toFin j),
    fun h j => h _⟩

theorem variants_free_iff : (variants T).summary = .free ↔ ∀ w j, o.info w j = .free := by
  rw [Fields.summary_free_iff]; simp only [variants, fields_free_iff]
  exact ⟨fun h w => by rw [← (shapeOf T).variants.from_to w]; exact h _,
    fun h j => h _⟩

theorem fields_indirect_iff : (fields T v).summary = .indirect ↔ ∃ j, j ∈ either T v := by
  rw [Fields.summary_indirect_iff]
  simp only [either, select, positions, Fields.either, List.mem_map]
  exact ⟨fun ⟨j, h⟩ => ⟨_, j, h, rfl⟩, fun ⟨_, j, h, _⟩ => ⟨j, h⟩⟩

theorem variants_indirect_iff :
    (variants T).summary = .indirect ↔ ∃ w j, j ∈ either T w := by
  rw [Fields.summary_indirect_iff]
  simp only [Fields.mem_either, variants, Fields.summary_ne_direct, false_or, fields_indirect_iff]
  exact ⟨fun ⟨j, h⟩ => ⟨_, h⟩, fun ⟨w, h⟩ => ⟨(shapeOf T).variants.toFin w, by rw [Slots.from_to]; exact h⟩⟩

theorem Policy.tagged_free (tag x : Info) :
    (Policy.tagged tag).summary x = .free ↔ tag = .free ∧ x = .free := by
  cases tag <;> cases x <;> decide

theorem Policy.tagged_indirect (tag x : Info) :
    (Policy.tagged tag).summary x = .indirect ↔ tag.hasPointer ∨ x.hasPointer := by
  cases tag <;> cases x <;> decide

theorem Info.withArm_free (x : Info) (a : Option Info) :
    x.withArm a = .free ↔ x = .free ∧ a.getD .free = .free := by
  cases a with
  | none => simp [Info.withArm]
  | some y => exact (Policy.tagged_free y x).trans and_comm

theorem Info.withArm_hasPointer (x : Info) (a : Option Info) :
    (x.withArm a).hasPointer ↔ x.hasPointer ∨ (a.getD .free).hasPointer := by
  cases a with
  | none => simp [Info.withArm]
  | some y => cases x <;> cases y <;> decide

theorem Info.withArm_singleton (x : Info) :
    (Fields.mk (fun _ : Fin 1 => x)).summary.withArm (some x) = x.nested := by
  cases x <;> rfl

theorem grouped_payloads_free (h : c.policy = .payloads) :
    @stored T _ c o (ArmInfo.grouped T) = .free ↔ ∀ w j, o.info w j = .free := by
  unfold stored alternatives nominal?
  rw [h]
  exact variants_free_iff T

variable [arms : ArmInfo T]

omit o in
theorem nominal_child {kind : Info} (h : nominal? T v = some kind) :
    kind = (arms.child v).info := by
  unfold nominal? at h
  unfold ArmInfo.child
  split at h <;> cases he : arms.evidence? v <;> simp_all

theorem alternatives_free_iff : (alternatives T).summary = .free ↔
    (∀ w j, o.info w j = .free) ∧ NominalFree T := by
  simp only [← variants_free_iff, Fields.summary_free_iff, alternatives, Info.withArm_free, forall_and]
  exact and_congr_right fun _ => ⟨fun h v => by rw [← (shapeOf T).variants.from_to v]; exact h _,
    fun h _ => h _⟩

theorem alternatives_indirect_iff : (alternatives T).summary = .indirect ↔
    (∃ w j, j ∈ either T w) ∨ NominalPointer T := by
  simp only [← variants_indirect_iff, Fields.summary_indirect_iff, Fields.mem_either,
    ← Info.hasPointer_iff, alternatives, Info.withArm_hasPointer, exists_or]
  exact or_congr_right ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨v, h⟩ => ⟨(shapeOf T).variants.toFin v, by rw [Slots.from_to]; exact h⟩⟩

theorem stored_payloads_free (h : c.policy = .payloads) :
    stored T = .free ↔ (∀ w j, o.info w j = .free) ∧ NominalFree T := by
  simpa [stored, h, Policy.summary] using alternatives_free_iff T

theorem stored_payloads_indirect (h : c.policy = .payloads) :
    stored T = .indirect ↔ (∃ w j, j ∈ either T w) ∨ NominalPointer T := by
  simpa [stored, h, Policy.summary] using alternatives_indirect_iff T

theorem stored_tagged_free (tag : Info) (h : c.policy = .tagged tag) :
    stored T = .free ↔ tag = .free ∧ (∀ w j, o.info w j = .free) ∧ NominalFree T := by
  rw [stored, h, Policy.tagged_free, alternatives_free_iff]

theorem stored_tagged_indirect (tag : Info) (h : c.policy = .tagged tag) :
    stored T = .indirect ↔ tag.hasPointer ∨ (∃ w j, j ∈ either T w) ∨ NominalPointer T := by
  rw [stored, h, Policy.tagged_indirect]
  simp only [Info.hasPointer_iff, Fields.summary_ne_direct, false_or, alternatives_indirect_iff]

theorem stored_tagOnly (tag : Info) (h : c.policy = .tagOnly tag) : stored T = tag := by
  simp [stored, h, Policy.summary]

theorem stored_free_slots (stores : c.policy.storesPayload) (h : stored T = .free) :
    (∀ w j, o.info w j = .free) ∧ NominalFree T := by
  cases hp : c.policy <;> first
    | exact (stored_payloads_free T hp).mp h
    | exact ((stored_tagged_free T _ hp).mp h).2 | simp [hp, Policy.storesPayload] at stores

theorem stored_nonfree_of_nominal {kind : Info} (slot : nominal? T v = some kind)
    (nonfree : kind ≠ .free) : stored T ≠ .free := by
  have stores : c.policy.storesPayload := by unfold nominal? at slot; split at slot <;> simp_all
  intro h
  exact nonfree (by simpa [slot] using (stored_free_slots T stores h).2 v)

/-- A nonfree child survives any number of ordinary by-value storage layers.
Use the effective slot when a field override has been selected. -/
theorem stored_nonfree_of_field (stores : c.policy.storesPayload) (nonfree : o.info v i ≠ .free) :
    stored T ≠ .free :=
  fun h => nonfree ((stored_free_slots T stores h).1 v i)

end Silmaril.PointerMeta
