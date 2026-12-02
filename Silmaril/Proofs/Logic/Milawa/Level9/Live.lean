module

public import Silmaril.Logic.Milawa.Level9.Live.Defs
public import Silmaril.Logic.Milawa.Level9.Typed.Thms
public import Silmaril.Logic.Milawa.World.Thms

public section

namespace Silmaril.Milawa.Level9.Live.Proofs

open Level1 (Appeal)
open ClauseRewrite.Live (Control urewrite)
open OrderedRewrite (Batch)

theorem compute_spec {ctx : Context} {worlds : List World} {index : Nat} {theory : String}
    {original : List Term} {computed : Computation}
    (success : compute ctx worlds index theory original = some computed) :
    ∃ world, World.resolve ctx index worlds = some world ∧ World.valid ctx world = true ∧
      original.mapM (fun term => urewrite (Control.fromWorld ctx world theory) world.urwn term true) =
        some computed.traces := by
  cases resolved : World.resolve ctx index worlds with
  | none => simp [compute, resolved] at success
  | some world =>
    have found := World.resolve_iff.mp resolved
    obtain ⟨_, shape, arity, environment⟩ := World.find_ok found.1 found.2
    have valid : World.valid ctx world = true := by simp [World.valid, shape, arity, environment]
    cases traced : original.mapM (fun term => urewrite (Control.fromWorld ctx world theory)
        world.urwn term true) with
    | none => simp [compute, resolved, traced] at success
    | some traces =>
      cases batch : Batch.ofList (Typed.forwardSteps traces [] []) with
      | none => simp [compute, resolved, traced, batch] at success
      | some steps =>
        simp [compute, resolved, traced, batch] at success
        obtain ⟨_, rfl⟩ := success
        exact ⟨world, rfl, valid, traced⟩

private theorem build_computation {ctx : Context} {original result : List Term} {goal : Formula}
    {claims : List Formula} {computed : Computation}
    (guard : computed.claimsGuard ctx original result goal claims = true)
    (arity : Level8.TraceArities ctx) (facts : computed.steps.rewriteFacts ctx)
    (proved : ∀ f ∈ claims, Level1.Derives ctx f) :
    ∃ (child witness : Appeal), [child.claim] = claims ∧
      computed.build ctx result child = some witness ∧ Level1.level.Accepts ctx witness goal := by
  cases forward : Level8.clause result with
  | none => simp [Computation.claimsGuard, forward] at guard
  | some front =>
    cases backward : Level8.clause result.reverse with
    | none => simp [Computation.claimsGuard, forward, backward] at guard
    | some back =>
      simp only [Computation.claimsGuard, forward, backward, Bool.and_eq_true, beq_iff_eq] at guard
      obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, claimsEq⟩, root⟩, _⟩, _⟩, source⟩ := guard
      obtain ⟨child, childChecked⟩ := Level1.derives_witness (proved front (by simp [claimsEq]))
      obtain ⟨reordered, formula, checked⟩ := Typed.reverseResidual_ok forward childChecked
      have same : reordered = back := Option.some.inj (formula.symm.trans backward)
      subst reordered
      have ⟨tree, claim⟩ := Level1.accepts_iff.mp checked
      have batchGuard : computed.steps.guard ctx [Typed.reverseResidual child result []] = true := by
        rw [computed.steps.guard_claims]
        simpa only [List.map_cons, List.map_nil, claim] using source
      have forest : Appeal.checkForest ctx [Typed.reverseResidual child result []] = true := by
        simp [Appeal.checkForest, tree]
      obtain ⟨witness, built, accepted⟩ := computed.steps.build_of_guard batchGuard arity facts forest
      exact ⟨child, witness, by simp [claimsEq, (Level1.accepts_iff.mp childChecked).2],
        built, root ▸ accepted⟩

theorem build_from_claims {ctx : Context} {worlds : List World} {index : Nat} {theory : String}
    {original result : List Term} {goal : Formula} {claims : List Formula} {computed : Computation}
    (success : compute ctx worlds index theory original = some computed)
    (guard : claimsGuard ctx worlds index theory original result goal claims = true)
    (arity : Level8.TraceArities ctx) (facts : computed.steps.rewriteFacts ctx)
    (proved : ∀ f ∈ claims, Level1.Derives ctx f) :
    ∃ (child witness : Appeal), [child.claim] = claims ∧
      computed.build ctx result child = some witness ∧ Level1.level.Accepts ctx witness goal :=
  build_computation (by simpa [claimsGuard, success] using guard) arity facts proved

end Silmaril.Milawa.Level9.Live.Proofs
