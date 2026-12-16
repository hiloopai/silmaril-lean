module

public import Silmaril.SSA.AssertionFlowcharts.Nested.Effects
public import Silmaril.SSA.AssertionFlowcharts.Nested.Example
import Silmaril.Proofs.SSA.AssertionFlowcharts.Nested.Example

/-! Check the nested flowchart at both inputs and derive the equation. -/

public section

namespace Silmaril.SSA.AssertionFlowcharts.Nested.Example

open _root_.SSA Ref AssertionCompleteness

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig} (I : Model N S W)

theorem left : (realize I (nested S)).den (.unit, .inl .unit) = Tree.ret (.inr .unit) :=
  Proofs.left I

theorem right : (realize I (nested S)).den (.unit, .inr .unit) = ⊥ :=
  Proofs.right I

theorem agree (γ : I.env [Bit S]) : (realize I (nested S)).den γ = (realize I (direct S)).den γ :=
  Proofs.agree I γ

theorem control (sp : Specs I) {e : EffAlg I} (E : PureEffects e) :
    PureLoop.Control sp e (Pointers.unrestricted I _ _) (realize I (nested S)) (realize I (direct S)) .top :=
  of_den_eq E (by simp [nested, blocks, Pure, realize]) (by simp [direct, Pure, realize])
    (fun γ _ => agree I γ)

/-- The bare soundness interface also permits an identity with no
predicates. This demonstrates the extra hypothesis in the positive result. -/
example : ¬ PureEffects { SpawnLaws.observationEffects I with one := False } := by
  intro E
  have h : False = True := congrArg Fx.det (E.one [])
  exact h.mpr trivial

example (i : Interpretation S) (sp : Specs i.model) :
    (Partial.language S).C3 i sp (SpawnLaws.observationEffects i.model) :=
  observation_C3 i sp

end Silmaril.SSA.AssertionFlowcharts.Nested.Example
