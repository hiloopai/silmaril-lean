module

public import Silmaril.SSA.KrishnaswamiLift.Generic.Defs
public import Silmaril.SSA.KrishnaswamiStep2.Conc.CtxTy.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/CtxTy.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.V2cf150ea.Ref

/-!
A context has one hole. The twelve frames with a second subterm
require a partial typing of that subterm in the current calculus.
Reuse Krishnaswami's constructor types, replacing the side typings
and the recursive occurrences. The kernel checks an ordinary inductive.
The context syntax, hole judgements and plugging operation are shared.
-/

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let src := ``SSA.Vff77e904.Ref.CCtxDer
  let dst := `SSA.V2cf150ea.Ref.CCtxDer
  let convert (ty : Expr) := ty.replace fun
    | .const n us =>
      if n == src then some (mkConst dst us)
      else if n == ``SSA.Vff77e904.Ref.CDerOn then some (mkConst ``CDerOn us)
      else none
    | _ => none
  let v ← getConstInfoInduct src
  let ctors ← v.ctors.mapM fun c => do
    let info ← getConstInfoCtor c
    return ({ name := c.replacePrefix src dst, type := convert info.type } : Constructor)
  addDecl <| .inductDecl v.levelParams v.numParams
    [{ name := dst, type := convert v.type, ctors }] false
  mkRecOn dst
  mkCasesOn dst
  IndPredBelow.mkBelow dst

end SSA.V2cf150ea.Ref
