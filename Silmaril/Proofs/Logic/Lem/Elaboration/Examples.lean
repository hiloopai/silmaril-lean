module

import all Silmaril.Logic.Lem.Surface.Parser.Declarations
import all Silmaril.Logic.Lem.Surface.Parser.Directives
import all Silmaril.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Logic.Lem.Surface.Parser.Patterns
import all Silmaril.Logic.Lem.Surface.Parser.Types
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Surface.Defs
public import Silmaril.Logic.Lem.Elaboration.Examples.Defs
import Silmaril.Logic.Lem.Core.Examples
meta import Lean.Elab.Tactic

namespace Silmaril.Logic.Lem.Elaboration.Examples.Proofs

private theorem ok_get {α : Type _} (s : Check α) (h : s.toOption.isSome) :
    s = .ok (s.toOption.get h) := by
  cases s with
  | error => cases h
  | ok => rfl

private theorem transfer {fs} (parsed : parseSources sources = .ok fs)
    {b : Development .hol fs} (linked : linkFiles .hol fs = .ok b)
    {p q : Claim b.world} (hp : b.claim? ["B", "p"] = some p) (hq : b.claim? ["B", "q"] = some q)
    (kp : p.kind = .assertion) (kq : q.kind = .assertion)
    (computed : ∀ D : Core.TypeModel, @Claim.value _ D p = true)
    (eq : q.term = p.term.letIn (.var 0)) :
    ∃ d, linkSources .hol sources = .ok d ∧ Assertions d := by
  have proof : Certificate [p] q := by
    unfold Certificate
    rw [eq]
    exact Core.Examples.letProof p.term
  refine ⟨_, linkSources_ok parsed linked, p, q, hp, hq, kp, kq,
    ⟨proof⟩, Certificate.entails proof, ?_⟩
  intro D
  exact ⟨computed D, Certificate.sound proof (by simpa using computed D)⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
public theorem verified : ∃ d, linkSources .hol sources = .ok d ∧ Assertions d := by
  have parsed : parseSources sources = parseSources sources := rfl
  conv at parsed => rhs; cbv
  refine transfer parsed (ok_get _ (by decide +kernel))
    (Option.some_get (by decide +kernel)).symm (Option.some_get (by decide +kernel)).symm ?_ ?_ ?_ ?_
  -- Construct only Eq.refl. Kernel conversion checks the actual linked
  -- values and terms without expanding the entire development in the elaborator.
  all_goals
    intros
    run_tac Lean.Elab.Tactic.liftMetaTactic1 fun g => do
      let some (_, _, rhs) := (← Lean.Meta.whnf (← g.getType)).eq? | throwError "expected equality"
      g.assign (← Lean.Meta.mkEqRefl rhs)
      return none

end Silmaril.Logic.Lem.Elaboration.Examples.Proofs
