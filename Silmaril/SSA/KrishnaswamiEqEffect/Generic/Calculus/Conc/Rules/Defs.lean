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
    let ty ← if [`eqEffectReg, `eqEffectLab].contains sh then
      forallBoundedTelescope ty iv.numParams fun ps body =>
        withLocalDecl `b' .implicit (mkConst ``Bool) fun b => do
          let body := body.replace fun e => if e.isConstOf ``Bool.false then some b else none
          mkForallFVars (ps.push b) body
    else pure ty
    return ({ name := target ++ sh, type := ty } : Constructor)
  addDecl <| Declaration.inductDecl iv.levelParams iv.numParams
    [{ name := target, type := iv.type, ctors }] false
  mkRecOn target
  mkCasesOn target
  IndPredBelow.mkBelow target

end SSA.Va743ddf4.Ref
