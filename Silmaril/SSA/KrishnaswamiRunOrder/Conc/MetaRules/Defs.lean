module

public import Silmaril.SSA.KrishnaswamiStageOps.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.Eq.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaRules.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

@[expose] public section

open Lean Meta Elab Command

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Specified.Ref (OpSpecs)

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

open Lean Meta Elab Command in
-- Krishnaswami's rule-set construction specialized to the operation-indexed judgment.
-- Share the earlier enumeration after checking every constructor and its order.
run_cmd do
  let srcName := ``CDer
  let flagName := ``CJudg.flag
  let enumName := ``CRuleD16
  let tgtName := `SSA.RunOrder.Ref.CDerOn
  let .inductInfo iv ← getConstInfo srcName | throwError "Expected the operation-indexed derivation"
  let .inductInfo ev ← getConstInfo enumName | throwError "Expected a rule enumeration"
  unless iv.ctors.map Name.getString! == ev.ctors.map Name.getString! do
    throwError "The rule enumeration differs from the operation-indexed derivation"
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

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {Sg : OpSpecs T} {Ax : CAx T}

/-- More rules derive more. -/
theorem CDerOn.mono {R R' : Bool → CRuleD16 → Prop} (hR : ∀ b c, R b c → R' b c) {j : CJudg T 𝓔}
    (h : CDerOn Sg 𝓔 Ax R j) : CDerOn Sg 𝓔 Ax R' j := by
  induction h <;> (rule_by_tag SSA.RunOrder.Ref.CDerOn <;> first | assumption | exact hR _ _ ‹_›)

/-- A judgement derivable with some of the rules is derivable. -/
theorem CDerOn.toCDer {R : Bool → CRuleD16 → Prop} {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) :
    CDer Sg 𝓔 Ax j := by
  induction h <;> (rule_by_tag SSA.RunOrder.Ref.CDer <;> assumption)

/-- A derivable judgement is derivable with every rule. -/
theorem CDer.toOn {j : CJudg T 𝓔} (h : CDer Sg 𝓔 Ax j) : CDerOn Sg 𝓔 Ax (fun _ _ => True) j := by
  induction h <;> (rule_by_tag SSA.RunOrder.Ref.CDerOn <;> first | assumption | exact trivial)

derive_rule_step CDer as CRuleD16, CStep

end Ref

end SSA.RunOrder
