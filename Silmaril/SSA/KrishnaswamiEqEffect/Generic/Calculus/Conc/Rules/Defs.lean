module

public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.Rules.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/Rules.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.

The judgement and the rule order are shared. Only the equality premise of
each transfer rule gains a bound flag. Rebuild the inductive in the kernel.

-/

@[expose] public section

namespace SSA.Va743ddf4.Ref

open SSA.Designated SSA.Designated.Ref
open SSA.Specified.Ref (OpSpecs)
open SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

export SSA.Vff77e904.Ref (CEffAlg CJudg CLaw)
export SSA.Ref (CRuleD16)
namespace CEqJ
export SSA.Vff77e904.Ref.CEqJ (judg)
end CEqJ

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let orig := ``SSA.V60339516.Ref.CDer
  let target := `SSA.Va743ddf4.Ref.CDer
  let iv ← getConstInfoInduct orig
  let ctors ← iv.ctors.mapM fun n => do
    let ci ← getConstInfoCtor n
    let ty := ci.type.replace fun e =>
      if e.isConstOf orig then some (mkConst target e.constLevels!) else none
    let sh := Name.mkSimple n.getString!
    let ty ← if [`eqEffectReg, `eqEffectLab].contains sh then do
      let eqName := if sh == `eqEffectReg then ``SSA.Vff77e904.Ref.CJudg.eqReg
        else ``SSA.Vff77e904.Ref.CJudg.eqLab
      let eqCtor ← getConstInfoCtor eqName
      forallBoundedTelescope ty iv.numParams fun ps body =>
        withLocalDecl `b' .implicit (mkConst ``Bool) fun b => do
          -- Only change the first field of the equation in this rule.
          let updated := body.replace fun e =>
            if e.isAppOfArity eqName (eqCtor.numParams + 1) && e.appArg!.isConstOf ``Bool.false
            then some (mkApp e.appFn! b) else none
          if updated == body then throwError "No false equality premise in {n}"
          mkForallFVars (ps.push b) updated
    else pure ty
    return ({ name := target ++ sh, type := ty } : Constructor)
  addDecl <| Declaration.inductDecl iv.levelParams iv.numParams
    [{ name := target, type := iv.type, ctors }] false
  mkRecOn target
  mkCasesOn target
  IndPredBelow.mkBelow target

end SSA.Va743ddf4.Ref
