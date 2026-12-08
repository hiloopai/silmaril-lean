module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.TypeSectionCore.Defs
import Silmaril.Wasm.Wax.Full.Compile.Validate.TypeSection.Thms
import Silmaril.Wasm.Wax.Full.Compile.Validate.CoreSuper.Thms

public section

/-! # The type section with declarative supertype matching: proofs -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.TypeSectionCore

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

theorem typeDefOk_iff_core {E : TypeEnv} {stop x : Nat} {s : BSubType} :
    TypeDefOk E stop x s ↔ TypeDefOkC E stop x s := by
  constructor
  · intro h
    exact ⟨h.refsInScope, h.superBefore, fun y hy => by
      obtain ⟨t, ht, hc⟩ := h.superMatch y hy
      exact ⟨t, ht, coreSuperOk_iff.mp hc⟩, h.cont, h.superExt⟩
  · intro h
    exact ⟨h.refsInScope, h.superBefore, fun y hy => by
      obtain ⟨t, ht, hc⟩ := h.superMatch y hy
      exact ⟨t, ht, coreSuperOk_iff.mpr hc⟩, h.cont, h.superExt⟩

theorem groupsOk_iff_core {E : TypeEnv} :
    ∀ (base : Nat) (gs : List BRecType), GroupsOk E base gs ↔ GroupsOkC E base gs
  | _, [] => by simp [GroupsOk, GroupsOkC]
  | base, g :: gs => by
    simp only [GroupsOk, GroupsOkC, typeDefOk_iff_core, groupsOk_iff_core (base + g.size) gs]

theorem typeSectionOk_iff_core (gs : List BRecType) : TypeSectionOk gs ↔ TypeSectionOkC gs :=
  groupsOk_iff_core 0 _

theorem checkTypes_ok_iff_core (gs : List BRecType) :
    checkTypes gs = .ok () ↔ TypeSectionOkC gs :=
  (checkTypes_ok_iff gs).trans (typeSectionOk_iff_core gs)

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.TypeSectionCore
