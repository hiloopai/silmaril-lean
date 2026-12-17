module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.Rules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.Model.Thms

/-!
**Neel Krishnaswami**, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/Rules.lean`
at `029ee33c7f2a022ced9aab709519aa7b191b8c63`. See `NOTICES/KrishnaswamiSSA`.

Silmaril inserts the author's total rule after the partial rule, reusing
every other constructor type from the calculus with selectable equation flags.
-/

@[expose] public section

namespace SSA.V029ee33c.Ref

open Designated Designated.Ref
open Specified.Ref (OpSpecs)
open Nom SepAlg
open scoped Pointwise ProdAlg

export SSA.Vff77e904.Ref (CEffAlg CJudg CLaw)
namespace CEqJ
export SSA.Vff77e904.Ref.CEqJ (judg)
end CEqJ

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let old := ``SSA.Va743ddf4.Ref.CDer
  let dst := `SSA.V029ee33c.Ref.CDer
  let iv ← getConstInfoInduct old
  let total ← Term.elabType (← `(
    ∀ {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
      {W : Type} [NomSepAlg 𝔸 W] {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}
      {𝒪 : OpSpecs T} {𝓔 : CEffAlg T} {Ax : CAx T}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
      {r : CTm T Γ ξ l .reg} {ε : 𝓔.E Γ},
      Va743ddf4.Ref.CDer 𝒪 𝓔 (@Ax) (.reg .tot L r P ε) → 𝓔.pred .ro ε →
      LTyR.LocksetFree L → (F' F : CAssn T Γ) → (δ : 𝓔.E Γ) →
      Va743ddf4.Ref.CDer 𝒪 𝓔 (@Ax)
        (.reg .tot (((L.and F').star F).seq (𝓔.fx δ)) r ((P.and F').star F) (𝓔.seq ε δ))))
  Term.synthesizeSyntheticMVarsNoPostponing
  let total ← instantiateMVars total
  let redirect (ty : Expr) := ty.replace fun e =>
    if e.isConstOf old then some (mkConst dst e.constLevels!) else none
  let mut ctors := #[]
  for n in iv.ctors do
    let info ← getConstInfoCtor n
    ctors := ctors.push ({name := n.replacePrefix old dst, type := redirect info.type} : Constructor)
    if n == old ++ `roInv then
      ctors := ctors.push {name := dst ++ `roInvTot, type := redirect total}
  unless ctors.size == iv.ctors.length + 1 do throwError "Missing partial read-only rule"
  addDecl <| .inductDecl iv.levelParams iv.numParams
    [{name := dst, type := iv.type, ctors := ctors.toList}] false
  mkRecOn dst
  mkCasesOn dst
  IndPredBelow.mkBelow dst

end SSA.V029ee33c.Ref
