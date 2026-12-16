module

public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.Eq.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaRules.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

open Lean Meta Elab Command

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

/-- The flag of a judgement: that of an equation, and `false` for a typing.  A typing has no
equation at the flag `true` above it: the equation of a rule `eq-effect` is at `false`. -/
def Graded.CJudg.flag {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
    {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T} : Graded.CJudg T 𝓔 → Bool
  | .reg _ _ _ _ _ => false
  | .lab _ _ _ _ => false
  | .eqReg b _ _ _ _ => b
  | .eqLab b _ _ _ _ => b

-- Krishnaswami's rule-set construction specialized to the graded judgment.
-- Share the earlier enumeration after checking every constructor and its order.
run_cmd do
  let srcName := ``Graded.CDer
  let flagName := ``Graded.CJudg.flag
  let enumName := ``CRuleD16
  let tgtName := `SSA.Ref.Graded.CDerOn
  let .inductInfo iv ← getConstInfo srcName | throwError "Expected the graded derivation"
  let .inductInfo ev ← getConstInfo enumName | throwError "Expected a rule enumeration"
  unless iv.ctors.map Name.getString! == ev.ctors.map Name.getString! do
    throwError "The rule enumeration differs from the graded derivation"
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

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T} {Sg : SpecsD16 I} {Ax : CAx9BA T}

/-- More rules derive more. -/
theorem Graded.CDerOn.mono {R R' : Bool → CRuleD16 → Prop} (hR : ∀ b c, R b c → R' b c) {j : Graded.CJudg T 𝓔}
    (h : Graded.CDerOn Sg 𝓔 Ax R j) : Graded.CDerOn Sg 𝓔 Ax R' j := by
  induction h <;> (rule_by_tag SSA.Ref.Graded.CDerOn <;> first | assumption | exact hR _ _ ‹_›)

/-- A judgement derivable with some of the rules is derivable. -/
theorem Graded.CDerOn.toCDer {R : Bool → CRuleD16 → Prop} {j : Graded.CJudg T 𝓔} (h : Graded.CDerOn Sg 𝓔 Ax R j) :
    Graded.CDer Sg 𝓔 Ax j := by
  induction h <;> (rule_by_tag SSA.Ref.Graded.CDer <;> assumption)

/-- A derivable judgement is derivable with every rule. -/
theorem Graded.CDer.toOn {j : Graded.CJudg T 𝓔} (h : Graded.CDer Sg 𝓔 Ax j) : Graded.CDerOn Sg 𝓔 Ax (fun _ _ => True) j := by
  induction h <;> (rule_by_tag SSA.Ref.Graded.CDerOn <;> first | assumption | exact trivial)

/-- The judgement is a typing. -/
def Graded.CJudg.IsTy : Graded.CJudg T 𝓔 → Prop
  | .reg _ _ _ _ _ => True
  | .lab _ _ _ _ => True
  | .eqReg _ _ _ _ _ => False
  | .eqLab _ _ _ _ _ => False

derive_rule_step Graded.CDer as CRuleD16, Graded.CStep

end Ref

end SSA
