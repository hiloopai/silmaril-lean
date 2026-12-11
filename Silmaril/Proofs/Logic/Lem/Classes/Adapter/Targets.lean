module

public import Silmaril.Logic.Lem.Classes.Adapter.Mixed

public section
namespace Silmaril.Logic.Lem.Classes.Adapter.Proofs
open Core Elaboration

private theorem map_finRange_get {α} (xs : List α) :
    (List.finRange xs.length).map xs.get = xs := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

theorem targetClass_methods (c : Class) (is : List c.Field) (h : is.Sublist (List.finRange c.methods.length)) :
    (targetClass c is).methods = is.map c.methods.get := by
  cases is with
  | nil => rfl
  | cons i js =>
    by_cases lt : (i :: js).length < c.methods.length
    · simp [targetClass, properSelection, restrictClass, -List.length_cons, lt]
    · have he := h.eq_of_length_le (by simpa using Nat.le_of_not_gt lt)
      simp only [targetClass, properSelection, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        Bool.not_false, Bool.true_and, decide_eq_true_eq, lt]
      rw [he, map_finRange_get]

private def filterFields (flag : Bool) (name p : Surface.Name) (t : Surface.Target)
    (ms : List Surface.Method) (fs : List (String × Ty 1)) :=
  ((List.finRange fs.length).filter fun i =>
    Source.visible (.classDef flag name (.ty p) ms) t (fs.get i).1 i.val).map fs.get

private theorem fieldsIn (flag : Bool) (name p : Surface.Name)
    {ns x ms fs} (hf : Source.FieldsIn ns x ms fs) (t : Surface.Target) :
    Source.FieldsIn ns x (activeMethods t ms) (filterFields flag name p t ms fs) := by
  induction hf with
  | nil => exact .nil
  | cons ha _ ih =>
    unfold filterFields
    simp only [List.length_cons, List.finRange_succ, activeMethods, List.filter_cons,
      List.filter_map, Source.visible, List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero,
      List.getElem?_cons_zero, beq_self_eq_true, Bool.true_or, Bool.and_true]
    split <;> simp_all [List.map_map, Function.comp_def, filterFields, activeMethods, Source.visible]
    · exact .cons ha ih
    · exact ih

theorem targetFields {ns path flag name p ms c}
    (h : Source.ClassIn ns path (.classDef flag name (.ty p) ms) c) (t : Surface.Target) :
    Source.FieldsIn ns p.val (activeMethods t ms)
      (targetClass c (activeFields t (.classDef flag name (.ty p) ms) c)).methods := by
  rw [targetClass_methods c (activeFields t (.classDef flag name (.ty p) ms) c) List.filter_sublist]
  cases h with
  | mk _ _ _ _ _ hf _ => exact fieldsIn flag name p hf t

theorem sourceField_mem (c : Class) (is : List c.Field) (i : c.Field) :
    (∃ j, sourceField c is j = i) ↔ i ∈ is := by
  constructor
  · rintro ⟨j, rfl⟩
    exact List.getElem_mem _
  · intro h
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp h
    exact ⟨⟨j.val, by simp [restrictClass]⟩, rfl⟩

theorem factoryProfile {w ctx ns raw a cs} (h : FactoryFields w ctx ns raw a cs) :
    a.profile.cls = ctx.carrierClass raw.profile.cls ∧ a.profile.spec = raw.profile.spec ∧
    a.profile.isDefault = raw.profile.isDefault ∧ a.params = raw.params := by
  cases h with
  | whole no pick => simp [Context.carrierClass, no, pick]
  | selected B no pick _ _ _ => simp [restrictInstance, Context.carrierClass, no, pick]

variable {w : World} {ns : Namespace} {ctx : Context}

theorem hidden {a B js cs} (h : Hidden w ctx ns a B js cs)
    (hc : ∀ c ∈ cs, c.Lowered (w := w)) (i : a.profile.cls.Field) (hi : i ∈ js) :
    InactiveField w ctx ns ns.unavailable a B i ∨
      ∃ (u : Term w.frag a.profile.spec.ctx (a.profile.cls.field a.profile.spec.plain.body i))
        (c : DeclPremise w.frag),
        ChildOf ns a.params (slots a.profile.spec) (a.bodies i).val u c ∧ c.Lowered (w := w) := by
  induction h with
  | nil => cases hi
  | typed ht _ ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · exact .inl ht
    · exact ih hc hi
  | child u ht _ ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · exact .inr ⟨u, _, ht, hc _ (by simp)⟩
    · exact ih (fun c h => hc c (.tail _ h)) hi

end Silmaril.Logic.Lem.Classes.Adapter.Proofs
