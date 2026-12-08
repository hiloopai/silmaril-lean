module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.TypeSectionDecl.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
import Silmaril.Wasm.Wax.Full.Compile.Validate.TypeSectionCore.Thms
import Silmaril.Wasm.Wax.Full.Compile.Validate.SubtypeDecl.Thms

public section

/-! # The type section, with no Boolean subtyping: proofs -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.TypeSectionDecl

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

variable {E : TypeEnv}

theorem valDescends_of_all (hd : ∀ x, Descends E x) (t : BValType) : ValDescends E t := by
  rcases t with _ | _ | _ | _ | _ | ⟨_, a⟩ | _ <;> try trivial
  cases a <;> first | exact hd _ | trivial

theorem valSub_iff_all (hd : ∀ x, Descends E x) {t u : BValType} :
    E.valSub t u = true ↔ ValSub E t u := valSub_iff (valDescends_of_all hd t)

theorem defSub_iff_all (hd : ∀ x, Descends E x) {x y : Nat} :
    E.defSub x y = true ↔ DefSubD E x y := defSub_iff_of_descends (hd x)

theorem fieldSubOk_iff_D (hd : ∀ x, Descends E x) {f g : BFieldType} :
    FieldSubOk E f g ↔ FieldSubOkD E f g := by
  unfold FieldSubOk FieldSubOkD
  cases f.typ <;> cases g.typ <;> simp only [valSub_iff_all hd]

theorem coreSuperOk_iff_D (hd : ∀ x, Descends E x) {s t : BSubType} :
    CoreSuperOk E s t ↔ CoreSuperOkD E s t := by
  unfold CoreSuperOk CoreSuperOkD
  cases s.typ <;> cases t.typ <;> simp only [valSub_iff_all hd, fieldSubOk_iff_D hd]

theorem clauseSub_iff_D (hd : ∀ x, Descends E x) {a b : Option Nat} :
    ClauseSub E.defSub a b ↔ ClauseSubD E a b := by
  cases a <;> cases b <;> simp only [ClauseSub, ClauseSubD, defSub_iff_all hd]

theorem superExtOk_iff_D (hd : ∀ x, Descends E x) {s : BSubType} :
    SuperExtOk E.types E.defSub s ↔ SuperExtOkD E s := by
  unfold SuperExtOk SuperExtOkD
  simp only [clauseSub_iff_D hd]
  apply forall_congr'; intro j; apply imp_congr_right; intro _
  apply exists_congr; intro t
  cases s.typ <;> cases t.typ <;> simp only [defSub_iff_all hd]

theorem typeDefOkC_iff_D (hd : ∀ x, Descends E x) {stop x : Nat} {s : BSubType} :
    TypeDefOkC E stop x s ↔ TypeDefOkD E stop x s := by
  constructor
  · intro h
    exact ⟨h.refsInScope, h.superBefore,
      fun y hy => (h.superMatch y hy).imp fun _ ⟨a, b⟩ => ⟨a, (coreSuperOk_iff_D hd).mp b⟩,
      h.cont, (superExtOk_iff_D hd).mp h.superExt⟩
  · intro h
    exact ⟨h.refsInScope, h.superBefore,
      fun y hy => (h.superMatch y hy).imp fun _ ⟨a, b⟩ => ⟨a, (coreSuperOk_iff_D hd).mpr b⟩,
      h.cont, (superExtOk_iff_D hd).mpr h.superExt⟩

theorem groupsOkC_iff_D (hd : ∀ x, Descends E x) :
    ∀ (base : Nat) (gs : List BRecType), GroupsOkC E base gs ↔ GroupsOkD E base gs
  | _, [] => Iff.rfl
  | base, g :: gs => by
    simp only [GroupsOkC, GroupsOkD, typeDefOkC_iff_D hd, groupsOkC_iff_D hd _ gs]

theorem superLt_of_groupsOkD : ∀ (base : Nat) (hs : List BRecType), GroupsOkD E base hs →
    ∀ i s, ((hs.flatMap fun g => g.toList.map (·.2))[i]? >>= (·.supertype)) = some s →
      s < base + i
  | _, [], _, i, s, h => by simp at h
  | base, g :: gs, ⟨hg, _, hr⟩, i, s, h => by
    rw [List.flatMap_cons, List.getElem?_append] at h
    split at h
    · rename_i hi
      simp only [List.length_map, Array.length_toList] at hi
      simp only [List.getElem?_map, Array.getElem?_toList, Array.getElem?_eq_getElem hi,
        Option.map_some, Option.bind_eq_bind, Option.bind_some] at h
      have := (hg i hi).superBefore s h
      omega
    · rename_i hi
      simp only [List.length_map, Array.length_toList] at hi h
      have := superLt_of_groupsOkD (base + g.size) gs hr (i - g.size) s h
      omega

theorem superLt_of_typeSectionOkD {gs : List BRecType} (h : TypeSectionOkD gs) :
    ∀ x s, (TypeEnv.ofGroups gs).sup? x = some s → s < x := by
  intro x s hs
  have := superLt_of_groupsOkD 0 _ h x s (by
    simpa [TypeEnv.sup?, TypeEnv.ofGroups, List.getElem?_toArray] using hs)
  omega

theorem checkTypes_ok_iff_decl (gs : List BRecType) :
    checkTypes gs = .ok () ↔ TypeSectionOkD gs := by
  constructor
  · intro h
    exact (groupsOkC_iff_D (descends_of_checkTypes h) _ _).mp ((checkTypes_ok_iff_core gs).mp h)
  · intro h
    have hd := descends_of_superLt (superLt_of_typeSectionOkD h)
    exact (checkTypes_ok_iff_core gs).mpr ((groupsOkC_iff_D hd _ _).mpr h)


theorem typeSectionOkC_iff_D (gs : List BRecType) : TypeSectionOkC gs ↔ TypeSectionOkD gs :=
  (checkTypes_ok_iff_core gs).symm.trans (checkTypes_ok_iff_decl gs)

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.TypeSectionDecl
