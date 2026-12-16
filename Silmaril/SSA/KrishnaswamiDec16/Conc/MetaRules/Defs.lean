module

public meta import Lean
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Eq.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaRules.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

open Lean Meta Elab Command

/-- `derive_rule_set I as E, J at f`: the enumeration `E` of the rules of the inductive predicate
`I`, and the predicate `J`: `I` with one more parameter `R : Bool → E → Prop`, where each rule has
the premise that `R` has it at the flag of its conclusion.  `f` gives the flag of an index of
`I`; the flag of a conclusion is `f` of it, computed, so it is `false`, `true` or a variable `b`
of the rule.  The premise is the first argument of the rule that is not implicit: it comes
first, or just after `b` when the flag is the variable `b`. -/
elab "derive_rule_set " src:ident " as " enumId:ident ", " tgtId:ident " at " flagId:ident :
    command => do
  let srcName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo src
  let flagName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo flagId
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
    let rTy ← mkArrow (mkConst ``Bool) (← mkArrow (mkConst enumName) (mkSort Level.zero))
    let newType ← forallBoundedTelescope iv.type iv.numParams fun ps body =>
      withLocalDeclD `rules rTy fun R => mkForallFVars (ps.push R) body
    let ctors ← iv.ctors.mapM fun c => do
      let ci ← getConstInfoCtor c
      let sh := Name.mkSimple c.getString!
      let ty ← forallBoundedTelescope ci.type iv.numParams fun ps body =>
        withLocalDecl `rules .implicit rTy fun R => do
          let oldHead := mkAppN (mkConst srcName us) ps
          let newHead := mkAppN (mkConst tgtName us) (ps.push R)
          let ty ← forallTelescope body fun args concl => do
            let fl ← whnf (← mkAppM flagName #[concl.appArg!])
            let hyp := mkApp2 R fl (mkConst (enumName ++ sh))
            let k := match args.findIdx? (· == fl) with
              | some i => i + 1
              | none => 0
            let rest ← mkForallFVars (args.extract k args.size) concl
            mkForallFVars (args.extract 0 k) (← mkArrow hyp rest)
          let ty' := ty.replace fun e => if e == oldHead then some newHead else none
          mkForallFVars (ps.push R) ty'
      pure ({ name := tgtName ++ sh, type := ty } : Constructor)
    addDecl <| Declaration.inductDecl lvls (iv.numParams + 1)
      [{ name := tgtName, type := newType, ctors }] false
    mkRecOn tgtName
    mkCasesOn tgtName

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

/-- The flag of a judgement: that of an equation, and `false` for a typing.  A typing has no
equation at the flag `true` above it: the equation of a rule `eq-effect` is at `false`. -/
def CJudgD16.flag {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
    {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} : CJudgD16 T 𝓔 → Bool
  | .reg _ _ _ _ _ => false
  | .lab _ _ _ _ => false
  | .eqReg b _ _ _ _ => b
  | .eqLab b _ _ _ _ => b

derive_rule_set CDerD16 as CRuleD16, CDerOnD16 at CJudgD16.flag

deriving instance DecidableEq for CRuleD16

/-- The rules but `eq-effect`. -/
def CRuleD16.NoEqEffect (c : CRuleD16) : Prop := c ≠ .eqEffectReg ∧ c ≠ .eqEffectLab

instance : DecidablePred CRuleD16.NoEqEffect := fun c =>
  inferInstanceAs (Decidable (c ≠ .eqEffectReg ∧ c ≠ .eqEffectLab))

/-- The rules but `eq-effect` have no rule `eq-effect`. -/
theorem CRuleD16.NoEqEffect.not_or :
    ¬ (CRuleD16.NoEqEffect .eqEffectReg ∨ CRuleD16.NoEqEffect .eqEffectLab) :=
  fun h => h.elim (fun h => h.1 rfl) fun h => h.2 rfl

/-- The rules but `eq-effect`, `det` and `fix-unif`: the rules that are sound of the equality of
pools, given its laws.  `det` is not known to be sound of the equality of pools
(`EqSem.DetSound`, `Conc/EqUnif.lean`), and `fix-unif` is here until uniformity (`EqSem.Unif`) is
proved of the equality of pools; both are sound of equality at a type.  The rule `fix-unif` for
names (`fixUnifN`) is among these rules: the equality of pools has what it asks
(`EqSem.pool_unifN`, `Thread/PoolUnifEq.lean`). -/
def CRuleD16.NoDet (c : CRuleD16) : Prop := c.NoEqEffect ∧ c ≠ .det ∧ c ≠ .fixUnif

instance : DecidablePred CRuleD16.NoDet := fun c =>
  inferInstanceAs (Decidable (c.NoEqEffect ∧ c ≠ .det ∧ c ≠ .fixUnif))

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T}

/-- More rules derive more. -/
theorem CDerOnD16.mono {R R' : Bool → CRuleD16 → Prop} (hR : ∀ b c, R b c → R' b c) {j : CJudgD16 T 𝓔}
    (h : CDerOnD16 Sg 𝓔 Ax R j) : CDerOnD16 Sg 𝓔 Ax R' j := by
  induction h <;> (rule_by_tag SSA.Ref.CDerOnD16 <;> first | assumption | exact hR _ _ ‹_›)

/-- A judgement derivable with some of the rules is derivable. -/
theorem CDerOnD16.toCDer {R : Bool → CRuleD16 → Prop} {j : CJudgD16 T 𝓔} (h : CDerOnD16 Sg 𝓔 Ax R j) :
    CDerD16 Sg 𝓔 Ax j := by
  induction h <;> (rule_by_tag SSA.Ref.CDerD16 <;> assumption)

/-- A derivable judgement is derivable with every rule. -/
theorem CDerD16.toOn {j : CJudgD16 T 𝓔} (h : CDerD16 Sg 𝓔 Ax j) : CDerOnD16 Sg 𝓔 Ax (fun _ _ => True) j := by
  induction h <;> (rule_by_tag SSA.Ref.CDerOnD16 <;> first | assumption | exact trivial)

/-- The rules of equality: those whose conclusion is an equation.  The two rules `eq-effect` are
rules of typing, with an equation as a premise. -/
def CRuleD16.isEq : CRuleD16 → Bool
  | .reflReg | .symmReg | .transReg | .eqConseq | .eqNarrowReg | .eqOr | .eqEx | .eqBot
  | .eqFrameReg | .effReg | .reflLab | .symmLab | .transLab | .eqSubLab | .eqNarrowLab
  | .eqFrameLab | .effLab | .eqMeet | .eqExLab | .congFst | .congSnd | .congPair | .congLam
  | .congFix | .congSletLab
  | .congApp | .congLet | .congLetpair | .congOp | .congOpFresh | .congCase | .congSletReg
  | .andBeta1 | .andBeta2 | .andEta | .topEta | .arrEta | .stoupBetaLab | .arrBeta | .letBeta
  | .prodBeta | .prodEta | .sumBetaL | .sumBetaR | .sumEta | .stoupBetaReg | .zeroEta | .rewrite
  | .fixBeta | .fixNat | .fixDiag | .fixUnique | .fixUnif | .fixUnifN | .det | .congObserve
  | .ghostAssnObserve | .congFork | .congJoin
  | .congDetach | .congNewlock | .congAcquire | .congRelease | .congDestroy | .law => true
  | _ => false

/-- The rules of `R` that are rules of typing. -/
def CRuleD16.Typing (R : Bool → CRuleD16 → Prop) (b : Bool) (c : CRuleD16) : Prop :=
  R b c ∧ c.isEq = false

/-- The judgement is a typing. -/
def CJudgD16.IsTy : CJudgD16 T 𝓔 → Prop
  | .reg _ _ _ _ _ => True
  | .lab _ _ _ _ => True
  | .eqReg _ _ _ _ _ => False
  | .eqLab _ _ _ _ _ => False

/-- The structural rules of the block of (S6): all but `frame`, `then`, `ro-inv` and `eq-effect`
(`CRule.isStr`, `Conc/MetaGen.lean`). -/
def CRuleD16.isGen : CRuleD16 → Bool
  | .forgetLab | .subLab | .narrowLab | .meet | .exLab | .conseq | .narrowReg | .or | .bot | .exReg
  | .forgetReg | .subEffectReg => true
  | _ => false

derive_rule_step CDerD16 as CRuleD16, CStepD16

end Ref

end SSA
