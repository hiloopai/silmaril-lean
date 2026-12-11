module

public import LinkedSites
public import HOL4Batch
public import Silmaril.Logic.Lem.Directives.Readback.Provenance.Grounded
meta import Lean.Util.CollectAxioms

/-! An exact declaration check and agreement in a single kernel model. -/

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Paired
open Directives.Readback.Provenance NativeFields HOL4.FromLem
attribute [local irreducible] Shallow.MaybeClaims.Whole.linked

/-- The shared model that validates all 54 readbacks also interprets
the seven selected operation sites. -/
theorem jointSites : ∃ (O : HOL4.TypeOps) (B : HOL4.FromLem.Library O) (S : HOL4.Signature O)
    (K : HOL4.KernelModel O) (std : @HOL4.FromLem.Standard _ world.types B K.families),
    Order.declared B S ∧ Options.declared B S ∧
    certificate.agreement (Ground.fromHOL4 K std (Options.declaredGlobals B S)) ∧
    (∀ xs (h : xs ∈ options), (HOL4.kernelRoom O).Sat (.mk K)
      (translateWith (Δ := []) (Options.declaredGlobals B S) (optionClaim h).2.checked.term (fun i => i.elim0)).lower) := by
  obtain ⟨O, B, S, K, _, ord, opt, std, _, m, _, _, _, _, claims⟩ := joint
  exact ⟨O, B, S, K, std, ord, opt, certificate.hol4 B S K std m, claims⟩

/-- Stronger declaration equality in the signature restricted to this
block. Certificate.exact recovers the lowerer's instance under any binder. -/
theorem exactSites : ∃ (O : HOL4.TypeOps) (B : HOL4.FromLem.Library O) (S : HOL4.Signature O)
    (K : HOL4.KernelModel O) (std : @HOL4.FromLem.Standard _ world.types B K.families),
    Options.declared B S ∧ query.declared B S Maybe.logic ∧
    certificate.agreement (Ground.fromHOL4 K std (Options.declaredGlobals B S)) ∧
    (∀ xs (h : xs ∈ options), (HOL4.kernelRoom O).Sat (.mk K)
      (translateWith (Δ := []) (Options.declaredGlobals B S) (optionClaim h).2.checked.term (fun i => i.elim0)).lower) := by
  obtain ⟨O, B, S, sep, names, schemes⟩ := Maybe.available
  obtain ⟨K, std, m⟩ := Options.consistent B S optionInputs.view names sep
  refine ⟨O, B, S, K, std, names, schemes, certificate.hol4 B S K std m, ?_⟩
  intro xs hit
  exact option_sat B S K std hit names (fun r hr => (Instances.hol4_iff _ _ std _ r).mpr
    (m r (Equation.covers_subset (eq := Ground.symbolEq) rfl hr)) _ _)
    ((Options.nativeSpec optionInputs.view).hol4_of_agrees _ K std _ m)

run_elab do
  for thm in [``jointSites, ``exactSites] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {thm}"
end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Paired
