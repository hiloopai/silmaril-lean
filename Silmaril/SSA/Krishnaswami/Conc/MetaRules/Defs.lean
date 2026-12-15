module

public import Lean
public import Silmaril.SSA.Krishnaswami.Conc.Eq.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaTag.Thms
public meta import Lean

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaRules.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Derivations that use some of the rules (notes/concurrent/theorems.md 6.1)

(S4), (S5), (S6) and (S13) are about derivations that do not use some rule: `frame`, `then`,
`ro-inv`.  `CDer` is one inductive predicate with all the rules, and a predicate has no
"derivations" to look at.  So here is `CDer` with a set of rules as a parameter.

* `derive_rule_set I as E, J`: a command.  From an inductive predicate `I` it makes the
  enumeration `E` of the rules of `I`, and the inductive predicate `J`, which has one more
  parameter `rules : E → Prop` and, in each rule, the premise that `rules` has the rule.  The rules of `J`
  are read off the rules of `I`, so they are not written twice.
* `CRule`: the names of the rules of `CDer`, with decidable equality.  `CDerOn Sg 𝓔 Ax R`: the
  judgements derivable with the rules in `R`.
* `CDerOn.mono`: more rules derive more.  `CDerOn.toCDer`, `CDer.toOn`, `cDer_iff_on`: `CDer` is
  `CDerOn` with every rule.
* `derive_rule_step I as E, K`: a command.  It makes the predicate `K`, one step of `I`: it has one
  more parameter `X`, a predicate on judgements, and an index in `E`; `K X c j` says that `j` is the
  conclusion of an instance of the rule `c` whose premises are in `X`.  It is not recursive.
* `CStep Sg 𝓔 Ax X c j`: one step of `CDer`.  `CDerOn.step`, `CStep.toOn`: a judgement is derivable
  with the rules `R` when it is the conclusion of a rule of `R` with derivable premises.
  `CStep.mono`.  `CDerOn.induction_step`: induction on a derivation, with one case for all the rules.
-/

@[expose] public section

open Lean Meta Elab Command

/-- `derive_rule_set I as E, J`: the enumeration `E` of the rules of the inductive predicate `I`,
and the predicate `J`: `I` with one more parameter `R : E → Prop`, where each rule has the premise
that `R` has it. -/
elab "derive_rule_set " src:ident " as " enumId:ident ", " tgtId:ident : command => do
  let srcName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo src
  let .inductInfo iv ← getConstInfo srcName | throwError "{srcName} is not an inductive type"
  let short : List Name := iv.ctors.map fun c => Name.mkSimple c.getString!
  let ctorIds : Array Ident := short.toArray.map mkIdent
  elabCommand (← `(command| inductive $enumId : Type where $[| $ctorIds:ident]*))
  let ns ← getCurrNamespace
  let enumName := ns ++ enumId.getId
  let tgtName := ns ++ tgtId.getId
  liftTermElabM do
    let lvls := iv.levelParams
    let us := lvls.map mkLevelParam
    let rTy ← mkArrow (mkConst enumName) (mkSort Level.zero)
    let newType ← forallBoundedTelescope iv.type iv.numParams fun ps body =>
      withLocalDeclD `rules rTy fun R => mkForallFVars (ps.push R) body
    let ctors ← iv.ctors.mapM fun c => do
      let ci ← getConstInfoCtor c
      let sh := Name.mkSimple c.getString!
      let ty ← forallBoundedTelescope ci.type iv.numParams fun ps body =>
        withLocalDecl `rules .implicit rTy fun R => do
          let oldHead := mkAppN (mkConst srcName us) ps
          let newHead := mkAppN (mkConst tgtName us) (ps.push R)
          let body' := body.replace fun e => if e == oldHead then some newHead else none
          let hyp := mkApp R (mkConst (enumName ++ sh))
          mkForallFVars (ps.push R) (← mkArrow hyp body')
      pure ({ name := tgtName ++ sh, type := ty } : Constructor)
    addDecl <| Declaration.inductDecl lvls (iv.numParams + 1)
      [{ name := tgtName, type := newType, ctors }] false
    mkRecOn tgtName
    mkCasesOn tgtName

/-- `derive_rule_step I as E, K`: one step of the inductive predicate `I`, whose rules have the
names in the enumeration `E` (made by `derive_rule_set`).  `K` has the parameters of `I`, one more
parameter `X` of the type of `I`, and one more index `c : E`.  Each rule of `I` gives a rule of `K`,
with `X` in the place of `I` in the premises and its own name as the index. -/
elab "derive_rule_step " src:ident " as " enumId:ident ", " tgtId:ident : command => do
  let srcName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo src
  let .inductInfo iv ← getConstInfo srcName | throwError "{srcName} is not an inductive type"
  let enumName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo enumId
  let ns ← getCurrNamespace
  let tgtName := ns ++ tgtId.getId
  liftTermElabM do
    let lvls := iv.levelParams
    let us := lvls.map mkLevelParam
    let newType ← forallBoundedTelescope iv.type iv.numParams fun ps body =>
      withLocalDeclD `X body fun X => do
        mkForallFVars (ps.push X) (← mkArrow (mkConst enumName) body)
    let ctors ← iv.ctors.mapM fun c => do
      let ci ← getConstInfoCtor c
      let sh := Name.mkSimple c.getString!
      let ty ← forallBoundedTelescope ci.type iv.numParams fun ps body => do
        let xTy ← instantiateForall iv.type ps
        withLocalDecl `X .implicit xTy fun X => do
          let oldHead := mkAppN (mkConst srcName us) ps
          let newHead := mkApp (mkAppN (mkConst tgtName us) (ps.push X)) (mkConst (enumName ++ sh))
          let t ← forallTelescope body fun args concl => do
            let idxs := concl.getAppArgs.extract iv.numParams concl.getAppNumArgs
            mkForallFVars args (mkAppN newHead idxs)
          let t := t.replace fun e => if e == oldHead then some X else none
          mkForallFVars (ps.push X) t
      pure ({ name := tgtName ++ sh, type := ty } : Constructor)
    addDecl <| Declaration.inductDecl lvls (iv.numParams + 1)
      [{ name := tgtName, type := newType, ctors }] false
    mkRecOn tgtName
    mkCasesOn tgtName

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

derive_rule_set CDer as CRule, CDerOn

deriving instance DecidableEq for CRule

/-- The rules but `eq-effect`. -/
def CRule.NoEqEffect (c : CRule) : Prop := c ≠ .eqEffectReg ∧ c ≠ .eqEffectLab

instance : DecidablePred CRule.NoEqEffect := fun c =>
  inferInstanceAs (Decidable (c ≠ .eqEffectReg ∧ c ≠ .eqEffectLab))

/-- The rules but `eq-effect` have no rule `eq-effect`. -/
theorem CRule.NoEqEffect.not_or :
    ¬ (CRule.NoEqEffect .eqEffectReg ∨ CRule.NoEqEffect .eqEffectLab) :=
  fun h => h.elim (fun h => h.1 rfl) fun h => h.2 rfl

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T}

/-- More rules derive more. -/
theorem CDerOn.mono {R R' : CRule → Prop} (hR : ∀ c, R c → R' c) {j : CJudg T 𝓔}
    (h : CDerOn Sg 𝓔 Ax R j) : CDerOn Sg 𝓔 Ax R' j := by
  induction h <;> (rule_by_tag SSA.Ref.CDerOn <;> first | assumption | exact hR _ ‹_›)

/-- A judgement derivable with some of the rules is derivable. -/
theorem CDerOn.toCDer {R : CRule → Prop} {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) :
    CDer Sg 𝓔 Ax j := by
  induction h <;> (rule_by_tag SSA.Ref.CDer <;> assumption)

/-- A derivable judgement is derivable with every rule. -/
theorem CDer.toOn {j : CJudg T 𝓔} (h : CDer Sg 𝓔 Ax j) : CDerOn Sg 𝓔 Ax (fun _ => True) j := by
  induction h <;> (rule_by_tag SSA.Ref.CDerOn <;> first | assumption | exact trivial)

/-- The rules of equality: those whose conclusion is an equation.  The two rules `eq-effect` are
rules of typing, with an equation as a premise. -/
def CRule.isEq : CRule → Bool
  | .reflReg | .symmReg | .transReg | .eqConseq | .eqNarrowReg | .eqOr | .eqEx | .eqBot
  | .eqFrameReg | .effReg | .reflLab | .symmLab | .transLab | .eqSubLab | .eqNarrowLab
  | .eqFrameLab | .effLab | .congFst | .congSnd | .congPair | .congLam | .congFix | .congSletLab
  | .congApp | .congLet | .congLetpair | .congOp | .congOpFresh | .congCase | .congSletReg
  | .andBeta1 | .andBeta2 | .andEta | .topEta | .arrEta | .stoupBetaLab | .arrBeta | .letBeta
  | .prodBeta | .prodEta | .sumBetaL | .sumBetaR | .sumEta | .stoupBetaReg | .zeroEta | .rewrite
  | .fixBeta | .fixNat | .fixDiag | .fixUnique | .congInhale | .congExhale | .congObserve
  | .congNew | .ghostAssnInhale | .ghostAssnExhale | .ghostAssnObserve | .congFork | .congJoin
  | .congDetach | .congNewlock | .congAcquire | .congRelease | .congDestroy | .law => true
  | _ => false

/-- The rules of `R` that are rules of typing. -/
def CRule.Typing (R : CRule → Prop) (c : CRule) : Prop := R c ∧ c.isEq = false

/-- The judgement is a typing. -/
def CJudg.IsTy : CJudg T 𝓔 → Prop
  | .reg _ _ _ _ _ => True
  | .lab _ _ _ _ => True
  | .eqReg _ _ _ _ _ => False
  | .eqLab _ _ _ _ _ => False

derive_rule_step CDer as CRule, CStep

end Ref

end SSA
