module

public import Silmaril.Logic.Milawa.Level9.Live.Defs
public import Silmaril.Logic.Milawa.Level9.Typed.Thms
public import Silmaril.Logic.Milawa.World.Thms
public import Silmaril.Logic.Milawa.Level8.Wrapper.Defs
import Silmaril.Logic.Milawa.Level9.Forward.Thms
import Silmaril.Logic.Milawa.ClauseRewrite.Thms

public section

namespace Silmaril.Milawa.Level9.Live.Proofs

open Level1 (Appeal)
open ClauseRewrite.Live (Control urewrite)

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
      by_cases originalOk : (original.isEmpty || !original.all (Level8.termAtbl ctx)) = true
      · simp [compute, resolved, originalOk] at success
      · simp [compute, resolved, originalOk, traced] at success
        subst computed
        exact ⟨world, rfl, valid, traced⟩

theorem computationGuardIff (computed : Computation) (ctx : Context) (original result : List Term)
    (goal : Formula) (claims : List Formula) :
    computed.claimsGuard ctx original result goal claims = true ↔
      Level8.clause original = some goal ∧ computed.traces.map (·.header.lhs) = original ∧
      computed.traces.map (·.header.rhs) = result ∧
      (∃ forward, Level8.clause result = some forward ∧ claims = [forward]) ∧
      computed.traces.all (Forward.traceOk ctx) = true := by
  cases forward : Level8.clause result <;>
    simp [Computation.claimsGuard, forward, Bool.and_eq_true, beq_iff_eq, and_assoc]

theorem build_checked {ctx : Context} {original result : List Term} {goal claim : Formula}
    {computed : Computation} {child : Appeal}
    (guard : computed.claimsGuard ctx original result goal [claim] = true)
    (ready : Level8.Wrapper.SourceContext ctx) (childOK : Level1.level.Accepts ctx child claim) :
    ∃ witness, computed.build ctx result child = some witness ∧ Level1.level.Accepts ctx witness goal := by
  obtain ⟨root, lhs, rhs, ⟨forward, forwardEq, claimsEq⟩, traceGuards⟩ :=
    (computationGuardIff _ _ _ _ _ _).1 guard
  have claimEq : claim = forward := (List.cons.inj claimsEq).1
  obtain ⟨backward, reverseEq, reversedOK⟩ := Typed.reverseResidual_ok forwardEq (claimEq ▸ childOK)
  have initialEq : Level8.clause ((computed.traces.map (·.header.rhs)).reverse ++ []) =
      some backward := by
    rw [rhs, List.append_nil]
    exact reverseEq
  obtain ⟨root', witness, rootEq, restored, accepted⟩ :=
    Forward.restore_checked ready traceGuards rfl initialEq reversedOK
  rw [ClauseRewrite.stateGoal_start, lhs] at rootEq
  have equal : root' = goal := Option.some.inj (rootEq.symm.trans root)
  exact ⟨witness, restored, equal ▸ accepted⟩

theorem build_from_claims {ctx : Context} {worlds : List World} {index : Nat} {theory : String}
    {original result : List Term} {goal : Formula} {claims : List Formula} {computed : Computation}
    (success : compute ctx worlds index theory original = some computed)
    (guard : claimsGuard ctx worlds index theory original result goal claims = true)
    (ready : Level8.Wrapper.SourceContext ctx)
    (proved : ∀ f ∈ claims, Level1.Derives ctx f) :
    ∃ (child witness : Appeal), [child.claim] = claims ∧
      computed.build ctx result child = some witness ∧ Level1.level.Accepts ctx witness goal := by
  have localGuard : computed.claimsGuard ctx original result goal claims = true := by
    simpa only [claimsGuard, success] using guard
  obtain ⟨_, _, _, ⟨forward, _, claimsEq⟩, _⟩ := (computationGuardIff _ _ _ _ _ _).1 localGuard
  obtain ⟨child, childOK⟩ := Level1.derives_witness (proved forward (by simp [claimsEq]))
  obtain ⟨witness, built, accepted⟩ := build_checked (claimsEq ▸ localGuard) ready childOK
  exact ⟨child, witness, by simp [claimsEq, (Level1.accepts_iff.mp childOK).2], built, accepted⟩

end Silmaril.Milawa.Level9.Live.Proofs
