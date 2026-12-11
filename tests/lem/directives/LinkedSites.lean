module

public import SiteLinks
public import QueryRows
public import Consumers
meta import Lean.Util.CollectAxioms

/-! The directive and proposition checks refer to the same four-file link. -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Paired
open Directives.Readback.Provenance NativeFields Shallow MaybeClaims.Whole
noncomputable section

attribute [local irreducible] prepared Standard.Prepared.rules Standard.prepare

private theorem inspectedSites : checkSites client :=
  success_view (result target selected)
    (fun b => checkSites ⟨plan target selected, AST.inputs, files.property, b⟩) (sitesChecked files.property)

attribute [local irreducible] linked
abbrev reader := Options.reader client optionInputs

def sites : Maybe.Links client optionInputs :=
  (Maybe.links? client optionInputs).get (by
    have h := inspectedSites
    rw [checkSites, (observations client inspected).2.2.2.choose_spec.1, Option.any_some] at h
    exact h)

def assertion (x : {xs // xs ∈ options}) : Consumer reader :=
  ⟨claimKey query.owner x.val, x.val, (optionClaim x.property).1, (optionClaim x.property).2⟩

def assertions := options.attach.map assertion

theorem exactFields : assertions.map Consumer.fields = options := by
  simp [assertions, List.map_map, Function.comp_def, assertion]

theorem exactKeys : claims (d := client) query = optionKeys := by
  unfold claims
  rw [(observations client inspected).1]
  exact labels.1

def certificate : Maybe.Certificate client optionInputs probes options where
  links := sites
  batch := {
    valid := declarationRows
    total := entireTable
    consumers := assertions
    exactFields := exactFields
    distinct := exactKeys.symm ▸ labels.2.1
    labels := by rw [exactKeys]; simp [assertions, List.map_map, Function.comp_def, assertion, optionKeys]
    inTheory := fun _ h => labels.2.2.2 _ (exactFields ▸ List.mem_map_of_mem h)
    seen := by rw [uses_fields, exactFields]; exact coverageRows.1 }

theorem everyUse {xs} (h : xs ∈ options) {r} (hr : r ∈ ToHOL.refs (optionClaim h).2.checked.term) :
    certificate.batch.origin r :=
  Batch.origin_iff.mpr ((Subject.claim _).uses (optionClaim h).2.checked.decoded hr)

theorem everyClaim (K : @Core.Model world.types Options.fragment) (ok : certificate.agreement K)
    {xs} (h : xs ∈ options) :
    letI := world.types
    (optionClaim h).2.checked.term.value K Fin.elim0 = true :=
  (certificate.value K ok (assertion ⟨xs,h⟩)).trans (holds (optionClaim h).1)

run_elab do
  for thm in [``replay, ``certificate, ``coverageRows, ``everyUse, ``everyClaim] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {thm}"
end
end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Paired
