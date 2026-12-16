module

public import Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Model
import Silmaril.Proofs.SSA.AssertionFlowcharts.ActiveLoop.Contracts
import Silmaril.Proofs.SSA.AssertionFlowcharts.ActiveLoop.Separate

/-!
# C3 with varying instructions and tests

New results about Neel Krishnaswami's framed, divergence-sensitive
outcome semantics. See the [guide](../README.md) for the model classes.
-/

public section

namespace Silmaril.SSA.AssertionFlowcharts.ActiveLoop

open _root_.SSA Ref Nom SepAlg AssertionCompleteness

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {I : Model N sig W} {Γ : Ctx sig} {P : Assn I Γ}

/-- A valid, unrestricted framed instruction specification implies progress. -/
theorem enabled_of_spec (h : ((specs I).sp .tick).Valid False) (w : W) : Enabled I w := by
  obtain ⟨O, he, ne, _⟩ := h .unit .unit w trivial emp w (join_emp w)
  exact ⟨O, he, Set.nonempty_iff_ne_empty.mpr ne⟩

theorem ready_of_enabled (h : ∀ w, Enabled I w) :
    (Assn.top (I := I) (Γ := Γ)).Entails (ready I Γ) :=
  Proofs.ready_all h

/-- Even after the first step, the remaining tree is the same action loop. -/
theorem active_unfolds (γ : I.env Γ) :
    (realize I active).den γ = Tree.node (call I) (fun _ => (realize I active).den γ) :=
  Proofs.unfolds γ

/-- A sufficient, action-level criterion for replacing the infinite
loop by silent divergence in the pinned sequential semantics. -/
theorem loop_eq (hp : P.Entails (ready I Γ)) (L : LTyR I Γ Exit) :
    EqReg L (realize I active) (realize I silent) P :=
  Proofs.plain hp L

theorem tested_eq (hp : P.Entails (ready I Γ)) :
    EqReg (.arr .unit .top .none) (realize I (tested active)) (realize I (tested silent)) P :=
  Proofs.tested_eq hp

/-- Exact boundary under the trivial precondition. If the test enters
the loop, any state in which the action faults or blocks refutes the equation. -/
theorem tested_iff :
    EqReg (I := I) (Γ := []) (.arr .unit .top .none)
      (realize I (tested active)) (realize I (tested silent)) .top ↔
    I.pop () .unit = .inl .unit ∨ ∀ w, Enabled I w :=
  Proofs.tested_iff

/-- Empty context, a unit exit, arbitrary pure test, unrestricted precondition. -/
theorem enabled_valid (i : World) :
    language.Valid i (Γ := []) (l := Exit) () (tested active) (tested silent) () :=
  Proofs.enabled_valid i

/-- All interpretations, with framed entry into a stable set of states. -/
theorem partial_valid (i : Interpretation sig) :
    partialLanguage.Valid i (Γ := []) (l := Exit) () (tested active) (tested silent) () :=
  Proofs.partial_valid i

theorem active_units : unitActions (tested (Γ := []) active) := Proofs.active_units

theorem silent_units : unitActions (tested (Γ := []) silent) := Proofs.silent_units

/-- Both flowcharts have partial typings with the same exit and
region effects, including `Fx.detNb` or the unrestricted `Fx.none`. -/
theorem typings {φ : Fx} (h : Fx.detNb.le φ) (P : Assn model Γ) :
    Der (specs model) effects (.reg .part (.arr .unit .top φ) (realize model (tested active)) P φ) ∧
    Der (specs model) effects (.reg .part (.arr .unit .top φ) (realize model (tested silent)) P φ) :=
  Proofs.typings h P

variable (e : EffAlg model)

/-- Failure of derivability for every satisfiable precondition and every
exit contract in the changing model. Intermediate regions are unrestricted. -/
theorem not_control {L : LTyR model Γ Exit} {P : Assn model Γ}
    (hp : ∃ γ, (P.sat γ).Nonempty) :
    ¬ ∃ d : Der (specs model) e
      (.eqReg L (realize model (tested active)) (realize model (tested silent)) P), ControlEq d :=
  Proofs.separates e hp

theorem not_C3At : ¬ language.C3At [] Exit changing (specs model) e :=
  Proofs.fails e

theorem not_C3 : ¬ language.C3 changing (specs model) e :=
  fun h => not_C3At e (h [] Exit)

theorem partial_not_C3At :
    ¬ partialLanguage.C3At [] Exit changing.toInterpretation (specs model) e :=
  Proofs.partial_fails e

theorem partial_not_C3 :
    ¬ partialLanguage.C3 changing.toInterpretation (specs model) e :=
  fun h => partial_not_C3At e (h [] Exit)

end Silmaril.SSA.AssertionFlowcharts.ActiveLoop
