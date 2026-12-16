module

public import Silmaril.SSA.Krishnaswami.Ref.Sound.Thms

/-!
# The equational rules in Neel Krishnaswami's C3

The constructors refer directly to the pinned `SSA.Ref.Der` constructors.
Typing, entailment and side conditions are those of the port, including
the guards of `fixUnique` and `fixSim`. Equational premises require a
recursive certificate. See [the source guide](../README.md).
-/

@[expose] public section

namespace Silmaril.SSA.AssertionCompleteness

open _root_.SSA Ref

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {sg : Specs I} {e : EffAlg I}

/-- Evidence that the *judgement* of `d` can be obtained by these equation
rules. Proof irrelevance makes this independent of which proof `d` is
given. No region axiom, ghost law or replacement rule is a constructor. -/
inductive ControlEq : {j : Judg I e} → Der sg e j → Prop
  | reflReg {Γ l L P r ε d1} :
      ControlEq (@Der.reflReg _ _ _ _ _ _ I sg e Γ l L P r ε d1)
  | symmReg {Γ l L P r r' d1} : ControlEq d1 →
      ControlEq (@Der.symmReg _ _ _ _ _ _ I sg e Γ l L P r r' d1)
  | transReg {Γ l L P r r' r'' d1 d2} : ControlEq d1 → ControlEq d2 →
      ControlEq (@Der.transReg _ _ _ _ _ _ I sg e Γ l L P r r' r'' d1 d2)
  | conseqEq {Γ l L P P' r r' d1 h2} : ControlEq d1 →
      ControlEq (@Der.conseqEq _ _ _ _ _ _ I sg e Γ l L P P' r r' d1 h2)
  | narrowEq {Γ l L L' P r r' d1 h2} : ControlEq d1 →
      ControlEq (@Der.narrowEq _ _ _ _ _ _ I sg e Γ l L L' P r r' d1 h2)
  | orEq {Γ l L P P' r r' d1 d2} : ControlEq d1 → ControlEq d2 →
      ControlEq (@Der.orEq _ _ _ _ _ _ I sg e Γ l L P P' r r' d1 d2)
  | exEq {Γ l L A P r r' d1} : ControlEq d1 →
      ControlEq (@Der.exEq _ _ _ _ _ _ I sg e Γ l L A P r r' d1)
  | botEq {Γ l L r r'} :
      ControlEq (@Der.botEq _ _ _ _ _ _ I sg e Γ l L r r')
  | frameEq {Γ l L P r r' d1 h2} : ControlEq d1 →
      ControlEq (@Der.frameEq _ _ _ _ _ _ I sg e Γ l L P r r' d1 h2)
  | effEq {Γ l L L' P r r' d1 h2} : ControlEq d1 →
      ControlEq (@Der.effEq _ _ _ _ _ _ I sg e Γ l L L' P r r' d1 h2)
  /- Structural rules for labels. -/
  | reflLab {Γ l L k M t d1} :
      ControlEq (@Der.reflLab _ _ _ _ _ _ I sg e Γ l L k M t d1)
  | symmLab {Γ l L k M t t' d1} : ControlEq d1 →
      ControlEq (@Der.symmLab _ _ _ _ _ _ I sg e Γ l L k M t t' d1)
  | transLab {Γ l L k M t t' t'' d1 d2} : ControlEq d1 → ControlEq d2 →
      ControlEq (@Der.transLab _ _ _ _ _ _ I sg e Γ l L k M t t' t'' d1 d2)
  | subEq {Γ l L k M M' t t' d1 h2} : ControlEq d1 →
      ControlEq (@Der.subEq _ _ _ _ _ _ I sg e Γ l L k M M' t t' d1 h2)
  | narrowEqLab {Γ l L L' k M t t' d1 h2} : ControlEq d1 →
      ControlEq (@Der.narrowEqLab _ _ _ _ _ _ I sg e Γ l L L' k M t t' d1 h2)
  | frameEqLab {Γ l L k M t t' d1 h2} : ControlEq d1 →
      ControlEq (@Der.frameEqLab _ _ _ _ _ _ I sg e Γ l L k M t t' d1 h2)
  | effEqLab {Γ l L L' k M M' t t' d1 h2 h3} : ControlEq d1 →
      ControlEq (@Der.effEqLab _ _ _ _ _ _ I sg e Γ l L L' k M M' t t' d1 h2 h3)
  /- Congruence for real syntax. -/
  | congFst {Γ l L k k' M₁ M₂ t t' d1} : ControlEq d1 →
      ControlEq (@Der.congFst _ _ _ _ _ _ I sg e Γ l L k k' M₁ M₂ t t' d1)
  | congSnd {Γ l L k k' M₁ M₂ t t' d1} : ControlEq d1 →
      ControlEq (@Der.congSnd _ _ _ _ _ _ I sg e Γ l L k k' M₁ M₂ t t' d1)
  | congPair {Γ l L k k' M₁ M₂ t t' s s' d1 d2} : ControlEq d1 → ControlEq d2 →
      ControlEq (@Der.congPair _ _ _ _ _ _ I sg e Γ l L k k' M₁ M₂ t t' s s' d1 d2)
  | congLam {Γ l L A P φ r r' d1} : ControlEq d1 →
      ControlEq (@Der.congLam _ _ _ _ _ _ I sg e Γ l L A P φ r r' d1)
  | congFix {Γ l L k k' K M s s' t t' d1 d2} : ControlEq d1 → ControlEq d2 →
      ControlEq (@Der.congFix _ _ _ _ _ _ I sg e Γ l L k k' K M s s' t t' d1 d2)
  | congSletLab {Γ l L k k' M K t t' s s' d1 d2} : ControlEq d1 → ControlEq d2 →
      ControlEq (@Der.congSletLab _ _ _ _ _ _ I sg e Γ l L k k' M K t t' s s' d1 d2)
  | congApp {Γ l L A P φ t t' v v' d1 h2} : ControlEq d1 →
      ControlEq (@Der.congApp _ _ _ _ _ _ I sg e Γ l L A P φ t t' v v' d1 h2)
  | congLet {Γ l L A P v v' r r' h1 d2} : ControlEq d2 →
      ControlEq (@Der.congLet _ _ _ _ _ _ I sg e Γ l L A P v v' r r' h1 d2)
  | congLetpair {Γ l L A B P v v' r r' h1 d2} : ControlEq d2 →
      ControlEq (@Der.congLetpair _ _ _ _ _ _ I sg e Γ l L A B P v v' r r' h1 d2)
  | congOp {Γ l L f v v' wit F r r' h1 d2} : ControlEq d2 →
      ControlEq (@Der.congOp _ _ _ _ _ _ I sg e Γ l L f v v' wit F r r' h1 d2)
  | congCase {Γ l L A B P v v' r₁ r₁' r₂ r₂' h1 d2 d3} : ControlEq d2 → ControlEq d3 →
      ControlEq (@Der.congCase _ _ _ _ _ _ I sg e Γ l L A B P v v' r₁ r₁' r₂ r₂' h1 d2 d3)
  | congSletReg {Γ l L k M P t t' r r' d1 d2} : ControlEq d1 → ControlEq d2 →
      ControlEq (@Der.congSletReg _ _ _ _ _ _ I sg e Γ l L k M P t t' r r' d1 d2)
  /- Beta, eta, and value rewrite. -/
  | andBeta1 {Γ l L k k' M t s d1 d2} :
      ControlEq (@Der.andBeta1 _ _ _ _ _ _ I sg e Γ l L k k' M t s d1 d2)
  | andBeta2 {Γ l L k k' M t s d1 d2} :
      ControlEq (@Der.andBeta2 _ _ _ _ _ _ I sg e Γ l L k k' M t s d1 d2)
  | andEta {Γ l L k k' M t d1 d2} :
      ControlEq (@Der.andEta _ _ _ _ _ _ I sg e Γ l L k k' M t d1 d2)
  | topEta {Γ l L M t d1 d2} :
      ControlEq (@Der.topEta _ _ _ _ _ _ I sg e Γ l L M t d1 d2)
  | arrEta {Γ l L A M t d1 d2} :
      ControlEq (@Der.arrEta _ _ _ _ _ _ I sg e Γ l L A M t d1 d2)
  | stoupBetaLab {Γ l L k k' M t s d1 d2} :
      ControlEq (@Der.stoupBetaLab _ _ _ _ _ _ I sg e Γ l L k k' M t s d1 d2)
  | arrBeta {Γ l L P ε ε' A r v d1 d2} :
      ControlEq (@Der.arrBeta _ _ _ _ _ _ I sg e Γ l L P ε ε' A r v d1 d2)
  | letBeta {Γ l L P ε ε' A r v d1 d2} :
      ControlEq (@Der.letBeta _ _ _ _ _ _ I sg e Γ l L P ε ε' A r v d1 d2)
  | prodBeta {Γ l L P ε ε' A B r v w d1 d2} :
      ControlEq (@Der.prodBeta _ _ _ _ _ _ I sg e Γ l L P ε ε' A B r v w d1 d2)
  | prodEta {Γ l L P ε ε' A B r v d1 d2} :
      ControlEq (@Der.prodEta _ _ _ _ _ _ I sg e Γ l L P ε ε' A B r v d1 d2)
  | sumBetaL {Γ l L P ε ε' A B v r₁ r₂ d1 d2} :
      ControlEq (@Der.sumBetaL _ _ _ _ _ _ I sg e Γ l L P ε ε' A B v r₁ r₂ d1 d2)
  | sumBetaR {Γ l L P ε ε' A B v r₁ r₂ d1 d2} :
      ControlEq (@Der.sumBetaR _ _ _ _ _ _ I sg e Γ l L P ε ε' A B v r₁ r₂ d1 d2)
  | sumEta {Γ l L P ε ε' A B v r d1 d2} :
      ControlEq (@Der.sumEta _ _ _ _ _ _ I sg e Γ l L P ε ε' A B v r d1 d2)
  | stoupBetaReg {Γ l L P ε ε' k t r d1 d2} :
      ControlEq (@Der.stoupBetaReg _ _ _ _ _ _ I sg e Γ l L P ε ε' k t r d1 d2)
  | zeroEta {Γ l L P ε ε' r r' u d1 d2} :
      ControlEq (@Der.zeroEta _ _ _ _ _ _ I sg e Γ l L P ε ε' r r' u d1 d2)
  | rewrite {Γ l L P ε ε' A v w r h1 d2 d3} :
      ControlEq (@Der.rewrite _ _ _ _ _ _ I sg e Γ l L P ε ε' A v w r h1 d2 d3)
  /- Iteration. -/
  | fixBeta {Γ l L k k' M s t d1 d2} :
      ControlEq (@Der.fixBeta _ _ _ _ _ _ I sg e Γ l L k k' M s t d1 d2)
  | fixNat {Γ l L k k' k'' M s u t d1 d2} :
      ControlEq (@Der.fixNat _ _ _ _ _ _ I sg e Γ l L k k' k'' M s u t d1 d2)
  | fixDiag {Γ l L k k' M s t d1 d2} :
      ControlEq (@Der.fixDiag _ _ _ _ _ _ I sg e Γ l L k k' M s t d1 d2)
  | fixUnique {Γ l L k k' O K M s t u ρ hρ h1 d2 d3 d4} : ControlEq d4 →
      ControlEq (@Der.fixUnique _ _ _ _ _ _ I sg e Γ l L k k' O K M s t u ρ hρ h1 d2 d3 d4)
  | fixSim {Γ l L k k' k'' m₁ m₂ K M M' s t t' h φ φ' φh h1 d2 d3 d4 d5 d6 d7} : ControlEq d7 →
      ControlEq (@Der.fixSim _ _ _ _ _ _ I sg e
        Γ l L k k' k'' m₁ m₂ K M M' s t t' h φ φ' φh h1 d2 d3 d4 d5 d6 d7)

end Silmaril.SSA.AssertionCompleteness
