module

public import LinkedSites
public import IsabelleBatch
meta import Lean.Util.CollectAxioms

/-! The observed specializations in the existing common Isabelle/HOL room. -/

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Paired
open Directives.Readback.Provenance NativeFields
attribute [local irreducible] Shallow.MaybeClaims.Whole.linked

/-- There is only one shared slot for the qualified instance. -/
theorem exactSlot {xs} (h : xs ∈ options) {r} (hr : r ∈ ToHOL.refs (optionClaim h).2.checked.term) :
    ∃! s, s ∈ Joint.table.instances ∧ Joint.table.key s = reader.names.key r := by
  have hit := Batch.placed Joint.options (everyUse h hr)
  exact ⟨_, hit, fun _ e => Joint.unique e.1 hit.1 (e.2.trans hit.2.symm)⟩

theorem jointSites :
    (∃ E : Lem.ToHOL.AtomEquiv world.types (Joint.table.layout sharedTypes) Fin.elim0 native.obj.as.object,
      certificate.agreement (Maybe.slotModel sharedTypes E)) ∧
    (∀ xs (h : xs ∈ options), Isabelle.Pure.Valid native.obj.as
      (claimIn opts Joint.options optionCovered (optionClaim h).2 h)) := by
  obtain ⟨⟨E, ok⟩, _, _, _, _, claims⟩ := joint
  exact ⟨⟨E, certificate.isabelle orderInputs sharedTypes E ok⟩, claims⟩

run_elab do
  for thm in [``exactSlot, ``jointSites] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {thm}"
end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Paired
