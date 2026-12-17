module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.Rules.Thms
public meta import Lean

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/MetaRules.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.

For the named exceptions the premise supplies the flag. Every other
constructor takes the flag of the conclusion. A qualified enumeration name reuses an existing type, which
is checked in constructor order before installing the new families.

-/

@[expose] public section

open Lean Meta Elab Command

meta def SSA.Va743ddf4.Ref.ruleFlag (srcName flagName : Name) (exc : List Name) (sh : Name) (args : Array Expr)
    (concl : Expr) : MetaM Expr := do
  let flC ← whnf (← mkAppM flagName #[concl.appArg!])
  if exc.contains sh then
    for a in args do
      let aty ← whnf (← inferType a)
      if aty.getAppFn.isConstOf srcName then
        let fa ← whnf (← mkAppM flagName #[aty.appArg!])
        if fa != flC then return fa
    throwError "{sh}: no premise at a flag other than that of the conclusion"
  else pure flC

/-- Krishnaswami's original command descriptor, including its syntax node tag.
This is data only. Silmaril registers the plain and exception forms separately
so that importing this version preserves the earlier command elaborator. -/
meta def SSA.Va743ddf4.Ref.ruleSetSyntax : Lean.ParserDescr :=
  .node `«commandDerive_rule_set_As_,_At_With_» 1022
    (.binary `andthen
      (.binary `andthen
        (.binary `andthen
          (.binary `andthen
            (.binary `andthen
              (.binary `andthen
                (.binary `andthen
                  (.binary `andthen (.symbol "derive_rule_set ") (.const `ident))
                  (.symbol " as "))
                (.const `ident))
              (.symbol ", "))
            (.const `ident))
          (.symbol " at "))
        (.const `ident))
      (.unary `optional (.binary `andthen (.symbol " with ") (.unary `many1 (.const `ident)))))

syntax "derive_rule_set " ident " as " ident ", " ident " at " ident " with " ident+ :
  command

elab_rules : command
  | `(derive_rule_set $src:ident as $enumId:ident, $tgtId:ident at $flagId:ident
      with $exc*) => do
  let excNames : List Name := exc.toList.map (·.getId)
  let srcName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo src
  let flagName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo flagId
  let .inductInfo iv ← getConstInfo srcName | throwError "{srcName} is not an inductive type"
  let short : List Name := iv.ctors.map fun c => Name.mkSimple c.getString!
  let ctorIds : Array Ident := short.toArray.map mkIdent
  if enumId.getId.isAtomic then
    elabCommand (← `(command| inductive $enumId : Type where $[| $ctorIds:ident]*))
  let ns ← getCurrNamespace
  let enumName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo enumId
  let ev ← getConstInfoInduct enumName
  unless iv.ctors.map Name.getString! == ev.ctors.map Name.getString! do
    throwError "Rule enumeration mismatch at {enumName}"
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
            let fl ← SSA.Va743ddf4.Ref.ruleFlag srcName flagName excNames sh args concl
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

syntax "derive_rule_step " ident " as " ident ", " ident " at " ident (" with " ident+)? :
  command

elab_rules : command
  | `(derive_rule_step $src:ident as $enumId:ident, $tgtId:ident at $flagId:ident
      $[with $exc*]?) => do
  let excNames : List Name := (exc.getD #[]).toList.map (·.getId)
  let srcName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo src
  let flagName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo flagId
  let .inductInfo iv ← getConstInfo srcName | throwError "{srcName} is not an inductive type"
  let enumName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo enumId
  let ns ← getCurrNamespace
  let tgtName := ns ++ tgtId.getId
  liftTermElabM do
    let lvls := iv.levelParams
    let us := lvls.map mkLevelParam
    let newType ← forallBoundedTelescope iv.type iv.numParams fun ps body =>
      withLocalDeclD `X body fun X => do
        mkForallFVars (ps.push X) (← mkArrow (mkConst enumName) (← mkArrow (mkConst ``Bool) body))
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
            let fl ← SSA.Va743ddf4.Ref.ruleFlag srcName flagName excNames sh args concl
            mkForallFVars args (mkAppN newHead (#[fl] ++ idxs))
          let t := t.replace fun e => if e == oldHead then some X else none
          mkForallFVars (ps.push X) t
      pure ({ name := tgtName ++ sh, type := ty } : Constructor)
    addDecl <| Declaration.inductDecl lvls (iv.numParams + 1)
      [{ name := tgtName, type := newType, ctors }] false
    mkRecOn tgtName
    mkCasesOn tgtName

namespace SSA.Va743ddf4.Ref

open SSA.Designated SSA.Designated.Ref
open SSA.Specified.Ref (OpSpecs)
open SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

derive_rule_set CDer as SSA.Ref.CRuleD16, CDerOn at SSA.Vff77e904.Ref.CJudg.flag with eqEffectReg eqEffectLab
derive_rule_step CDer as CRuleD16, CStep at SSA.Vff77e904.Ref.CJudg.flag with eqEffectReg eqEffectLab

/-- Forbid either effect transfer at the true equality flag. -/
def CRule.EqEffFalse (b : Bool) (c : CRuleD16) : Prop := b = false ∨ c.NoEqEffect

theorem CRule.EqEffFalse.noTrue :
    ¬ CRule.EqEffFalse true .eqEffectReg ∧ ¬ CRule.EqEffFalse true .eqEffectLab :=
  ⟨fun h => h.elim (fun h => Bool.noConfusion h) fun h => h.1 rfl,
    fun h => h.elim (fun h => Bool.noConfusion h) fun h => h.2 rfl⟩

/-- Extend a rule predicate by the equality rules at either flag. -/
def CRule.WithEq (R : Bool → CRuleD16 → Prop) (b : Bool) (c : CRuleD16) : Prop := R b c ∨ c.isEq = true

end SSA.Va743ddf4.Ref
