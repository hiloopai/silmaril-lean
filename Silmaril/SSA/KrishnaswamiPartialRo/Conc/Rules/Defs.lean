module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.Rules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Rules.lean
   Revision 60339516e2b6f1faa0aac140207081adfca4c53e. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.V60339516

open _root_.SSA.Designated _root_.SSA.Designated.Ref

open _root_.SSA.Specified.Ref (OpSpecs)
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}

export _root_.SSA.Vff77e904.Ref (CEffAlg CJudg CLaw)
namespace CEqJ
export _root_.SSA.Vff77e904.Ref.CEqJ (judg)
end CEqJ

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T}

/-! Decision 74 specializes only `roInv` to `.part` in the three rule
families. Its premise is now `F'.LocksetFree` unconditionally. The
judgements, law instances, rule names and remaining constructors
are Krishnaswami's preceding ones. This Silmaril command constructs
ordinary inductives with the changed constructor types. -/

open Lean Meta Elab Command in
run_cmd do
  let families := [``Vff77e904.Ref.CDer, ``Vff77e904.Ref.CDerOn, ``Vff77e904.Ref.CStep]
  let rename (n : Name) := n.replacePrefix `SSA.Vff77e904.Ref `SSA.V60339516.Ref
  let convert (e : Expr) := e.replace fun a => match a with
    | .const n us => if families.contains n then some (mkConst (rename n) us) else none
    | _ => none
  let specialize (ty : Expr) := Id.run do
    let part := ty.replace fun a => match a with
      | .forallE _ (.const ``Mode _) b _ => some (b.instantiate1 (mkConst ``Mode.part))
      | _ => none
    return part.replace fun a => match a with
      | .forallE _ h b _ =>
        if h.isAppOfArity ``Eq 3 && h.getAppArgs[1]!.isConstOf ``Mode.part &&
            h.getAppArgs[2]!.isConstOf ``Mode.part && b.isAppOf ``Designated.Ref.CAssn.LocksetFree then
          some (b.lowerLooseBVars 1 1)
        else none
      | _ => none
  liftTermElabM do
    let rules ← getConstInfoInduct ``CRuleD16
    for src in families do
      let iv ← getConstInfoInduct src
      unless iv.ctors.map Name.getString! == rules.ctors.map Name.getString! do
        throwError "Rule enumeration mismatch for {src}"
      let ctors ← iv.ctors.mapM fun c => do
        let info ← getConstInfoCtor c
        let ty := convert info.type
        let ty := if c.getString! == "roInv" then specialize ty else ty
        pure ({name := rename c, type := ty} : Constructor)
      let tgt := rename src
      addDecl <| Declaration.inductDecl iv.levelParams iv.numParams
        [{name := tgt, type := convert iv.type, ctors}] false
      mkRecOn tgt
      mkCasesOn tgt
      -- Only CDer is introduced by the author's inductive command.
      if src == ``Vff77e904.Ref.CDer then IndPredBelow.mkBelow tgt

/-- The equations: the judgements of equality that are derivable.  `b` is `true` where the laws
of threads and locks may be used; `CEq 𝒪 𝓔 Ax false` is "derived without a law of threads"
(decision 23 of notes/lab-assertions-fork.md §9). -/
abbrev CEq (𝒪 : OpSpecs T) (𝓔 : CEffAlg T) (Ax : CAx T) (b : Bool) (j : CEqJ T) : Prop :=
  CDer 𝒪 𝓔 Ax (CEqJ.judg b j)

variable {𝒪 : OpSpecs T} {Ax : CAx T}

/-- More rules derive more. -/
theorem CDerOn.mono {R R' : Bool → CRuleD16 → Prop} (hR : ∀ b c, R b c → R' b c) {j : CJudg T 𝓔}
    (h : CDerOn 𝒪 𝓔 Ax R j) : CDerOn 𝒪 𝓔 Ax R' j := by
  induction h <;> (rule_by_tag SSA.V60339516.Ref.CDerOn <;> first | assumption | exact hR _ _ ‹_›)

/-- A judgement derivable with some of the rules is derivable. -/
theorem CDerOn.toCDer {R : Bool → CRuleD16 → Prop} {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) :
    CDer 𝒪 𝓔 Ax j := by
  induction h <;> (rule_by_tag SSA.V60339516.Ref.CDer <;> assumption)

/-- A derivable judgement is derivable with every rule. -/
theorem CDer.toOn {j : CJudg T 𝓔} (h : CDer 𝒪 𝓔 Ax j) : CDerOn 𝒪 𝓔 Ax (fun _ _ => True) j := by
  induction h <;> (rule_by_tag SSA.V60339516.Ref.CDerOn <;> first | assumption | exact trivial)

end Ref

end SSA.V60339516
