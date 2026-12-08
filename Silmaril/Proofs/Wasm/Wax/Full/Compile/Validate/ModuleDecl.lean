module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.TypeSectionDecl.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.DeclSection.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteTail.Defs
import Silmaril.Wasm.Wax.Full.Compile.Validate.TypeSectionDecl.Thms
import Silmaril.Wasm.Wax.Full.Compile.Validate.DeclSection.Thms
import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteTry.Thms
import Silmaril.Wasm.Wax.Full.Compile.Validate.HintFree.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Metadata.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.Normalize.Defs

public section

/-! # The module verdict over the declarative sections: proofs -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.ModuleDecl

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

/-- The executable type and declaration conjuncts, replaced by their judgements. The
declaration iff needs the type section to pass, which both sides provide. -/
theorem sections_iff {m : Module} {cd : Bool} {P : Prop} :
    (checkTypes m.types = .ok () ∧ checkDecls m (moduleCtx m cd) = .ok () ∧ P) ↔
      (TypeSectionOkD m.types ∧ DeclsOk m (moduleCtx m cd) ∧ P) := by
  constructor
  · rintro ⟨ht, hd, hp⟩
    exact ⟨(checkTypes_ok_iff_decl _).mp ht, (checkDecls_ok_iff ht).mp hd, hp⟩
  · rintro ⟨ht, hd, hp⟩
    have ht' := (checkTypes_ok_iff_decl _).mpr ht
    exact ⟨ht', (checkDecls_ok_iff ht').mpr hd, hp⟩

theorem checkModule_ok_iff_decl_noHint {m : Module} {cd : Bool}
    (hh : ∀ c ∈ m.code, ∀ j ∈ preorderList c.body, isHintedNode j = false) :
    checkModule m cd = .ok ↔
      (cd = true ∨ Proposal.customDescriptors ∉ m.proposals) ∧
      TypeSectionOkD m.types ∧ DeclsOk m (moduleCtx m cd) ∧
      ∀ p ∈ m.code.zipIdx, CodeTypedB m cd p := by
  rw [checkModule_ok_iff_bodyB_noHint hh]
  exact and_congr_right fun _ => sections_iff

theorem checkModule_ok_iff_decl_detached {m : Module} {cd : Bool}
    (hd : ∀ c ∈ m.code, ∃ b, c.body = (detachHints b).1) :
    checkModule m cd = .ok ↔
      (cd = true ∨ Proposal.customDescriptors ∉ m.proposals) ∧
      TypeSectionOkD m.types ∧ DeclsOk m (moduleCtx m cd) ∧
      ∀ p ∈ m.code.zipIdx, CodeTypedB m cd p := by
  rw [checkModule_ok_iff_bodyB_detached hd]
  exact and_congr_right fun _ => sections_iff

theorem checkModule_eraseMetadata_ok_iff_decl (m : Module) (cd : Bool) :
    checkModule m.eraseMetadata cd = .ok ↔
      (cd = true ∨ Proposal.customDescriptors ∉ m.eraseMetadata.proposals) ∧
      TypeSectionOkD m.eraseMetadata.types ∧
      DeclsOk m.eraseMetadata (moduleCtx m.eraseMetadata cd) ∧
      ∀ p ∈ m.eraseMetadata.code.zipIdx, CodeTypedB m.eraseMetadata cd p := by
  rw [checkModule_eraseMetadata_ok_iff]
  exact and_congr_right fun _ => sections_iff

theorem checkModule_ok_iff_decl_of_checkMetadata {o : Output} {cd : Bool}
    (hm : checkMetadata o = .ok ()) :
    checkModule o.payload cd = .ok ↔
      (cd = true ∨ Proposal.customDescriptors ∉ o.payload.proposals) ∧
      TypeSectionOkD o.payload.types ∧ DeclsOk o.payload (moduleCtx o.payload cd) ∧
      ∀ p ∈ o.payload.code.zipIdx, CodeTypedB o.payload cd p := by
  rw [checkModule_ok_iff_bodyB_of_checkMetadata hm]
  exact and_congr_right fun _ => sections_iff

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.ModuleDecl
