module

public import Silmaril.Formats.Dasl.Object.Defs

public section

namespace Silmaril.Proofs.Formats.Dasl.Object

open Silmaril.Formats.Dasl

variable {Ref Ref' Name Next : Type}

theorem tree_map_injective {refs : Ref → Ref'} {names : Name → Next}
    (injRefs : Function.Injective refs) (injNames : Function.Injective names) :
    Function.Injective (Tree.map refs names) := by
  intro left
  induction left with
  | ref link =>
    intro right h
    cases right <;> simp only [Tree.map, reduceCtorEq, Tree.ref.injEq] at h
    exact congrArg _ (injRefs h)
  | obj name child ih =>
    intro right h
    cases right <;> simp only [Tree.map, reduceCtorEq, Tree.obj.injEq] at h
    rw [injNames h.1, ih h.2]
  | blob name bytes =>
    intro right h
    cases right <;> simp only [Tree.map, reduceCtorEq, Tree.blob.injEq] at h
    rw [injNames h.1, h.2]
  | dict keys values ih =>
    intro right h
    cases right <;> simp only [Tree.map, reduceCtorEq, Tree.dict.injEq] at h
    obtain ⟨rfl, h⟩ := h
    exact congrArg _ (funext fun key => ih key (congrFun (eq_of_heq h) key))
  | list len values ih =>
    intro right h
    cases right <;> simp only [Tree.map, reduceCtorEq, Tree.list.injEq] at h
    obtain ⟨rfl, h⟩ := h
    exact congrArg _ (funext fun index => ih index (congrFun (eq_of_heq h) index))
  | _ =>
    intro right h
    cases right <;> simp_all [Tree.map]

theorem named_rename_injective {names : Name → Next} (injective : Function.Injective names) :
    Function.Injective (Named.rename names) :=
  tree_map_injective (fun impossible => impossible.elim) injective

theorem rename_injective_iff {names : Name → Next} :
    Function.Injective (NamedObject.rename names) ↔ Function.Injective names := by
  constructor
  · intro injective left right h
    have := @injective (.blob left ByteArray.empty) (.blob right ByteArray.empty)
      (by simp [NamedObject.rename, h])
    simpa using this
  · intro injective left right h
    cases left <;> cases right <;> simp only [NamedObject.rename, reduceCtorEq,
      NamedObject.obj.injEq, NamedObject.blob.injEq] at h ⊢
    · exact ⟨injective h.1, named_rename_injective injective h.2⟩
    · exact ⟨injective h.1, h.2⟩

theorem erase_unit (tree : Named Unit) : tree.erase = tree :=
  (congrArg (fun names => Tree.map id names tree) (funext fun _ => rfl)).trans
    (Named.rename_id tree)

end Silmaril.Proofs.Formats.Dasl.Object
