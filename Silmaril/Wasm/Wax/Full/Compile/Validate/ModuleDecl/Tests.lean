module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.ModuleDecl.Thms

/-! # The module verdict over the declarative sections: tests

The production `checkModule` is kernel-evaluated on small modules, and the declarative
right-hand side of `checkModule_ok_iff_decl_noHint` is read off it, or refuted with it. -/

namespace Silmaril.Wasm.Wax.Full.Validate.ModuleDeclTests

open Target

/-- `[] → []`. -/
def fnT : BSubType := { typ := .func ⟨#[], #[]⟩, supertype := none, final := true }

/-- One function with an empty body, a memory, both exported. -/
def okMod : Module where
  types := [#[(none, fnT)]]
  functions := [0]
  memories := [{ min := 1, max := none }]
  exports := [{ name := "f", kind := .func, index := 0 }, { name := "m", kind := .memory, index := 0 }]
  code := [{ locals := [], body := [] }]

/-- The same, with both exports named `f`. -/
def dupMod : Module := { okMod with exports := okMod.exports.map ({ · with name := "f" }) }

theorem verdict_ok (m : Module) (cd : Bool) (h : (checkModule m cd == .ok) = true) :
    checkModule m cd = .ok := by simpa using h

/-- An empty body has no hinted node. -/
theorem okMod_noHint : ∀ c ∈ okMod.code, ∀ j ∈ preorderList c.body, isHintedNode j = false := by
  intro c hc; simp [okMod] at hc; subst hc; simp [preorderList]

theorem dupMod_noHint : ∀ c ∈ dupMod.code, ∀ j ∈ preorderList c.body, isHintedNode j = false :=
  okMod_noHint

/-- **The declarative sections, from the production verdict.** -/
theorem okMod_sections :
    TypeSectionOkD okMod.types ∧ DeclsOk okMod (moduleCtx okMod true) :=
  let h := (checkModule_ok_iff_decl_noHint okMod_noHint).1 (verdict_ok okMod true (by decide +kernel))
  ⟨h.2.1, h.2.2.1⟩

/-- **Refuted by the production verdict:** duplicate export names are not `DeclsOk`, given
everything else holds. -/
theorem dupMod_not :
    ¬ (TypeSectionOkD dupMod.types ∧ DeclsOk dupMod (moduleCtx dupMod true) ∧
        ∀ p ∈ dupMod.code.zipIdx, CodeTypedB dupMod true p) := fun ⟨ht, hd, hb⟩ => by
  have := (checkModule_ok_iff_decl_noHint dupMod_noHint (cd := true)).2 ⟨Or.inl rfl, ht, hd, hb⟩
  have hne : (checkModule dupMod true == .ok) = false := by decide +kernel
  simp [this] at hne

end Silmaril.Wasm.Wax.Full.Validate.ModuleDeclTests
