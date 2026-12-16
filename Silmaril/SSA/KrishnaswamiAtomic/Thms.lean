module

public import Silmaril.SSA.KrishnaswamiMarked.Thms
public import Silmaril.SSA.Krishnaswami599.Thms
meta import Lean.Elab.Command

/-!
# Neel Krishnaswami's SSA calculus with atomic pool safety

The Lean source of `ssa-v2` at `d0f15269497719d2a8091ced09a7ffb75c61d348`
is identical to the source at `59941fd`. This import keeps the earlier
marked names and adds exports for the new safety and context results.
See `docs/ssa/guides/ssa-krishnaswami-atomic.md` for hypotheses and examples.
-/

-- Export the changed declarations without creating new kernel constants.
open Lean in
run_cmd do
  let mut env ← getEnv
  for n in #[``SSA.RAV.Atomic.allocAtHolds599, ``SSA.RAV.Atomic.allocAtCl599,
      ``SSA.RAV.Atomic.atFam599, ``SSA.RAV.Atomic.ASafe599,
      ``SSA.RAV.Atomic.aSafe_allocAt_iff599, ``SSA.RAV.Atomic.aSafe_cas_iff599,
      ``SSA.RAV.Atomic.aSafe_xchg_iff599, ``SSA.RAV.Atomic.aSafe_unshare_iff599,
      ``SSA.RAV.RSafeDF.rel_map599, ``SSA.RAV.RSafeDF.above_map599] do
    let ns := n.getPrefix.replacePrefix `SSA `SSA.Marked
    let name := Name.str ns (n.getString!.dropEnd 3).toString
    if env.contains name || !(getAliases env name false).isEmpty then
      throwError "Conflicting export {name} for {n}"
    env := addAlias (env.registerNamespace ns) name n
  setEnv env

namespace SSA.Marked

namespace RAV.Atomic.ASafe
export SSA.RAV.Atomic.ASafe599 (old)
end RAV.Atomic.ASafe

namespace Ref.CCtx
export SSA.Ref.CCtx9BA (er_plug_congr)
end Ref.CCtx

namespace Ref.CCtxDer
export SSA.Ref.CCtxDer9BA (out_eq_of_er_eq out_eq_of_er_eq_any out_er_eq_of_eq_inner out_er_eq_of_eq_thr)
end Ref.CCtxDer

namespace Ref.CDerOn
export SSA.Ref.CDerOn9BA (ctxEqAt_inner ctxEqAt_thr)
end Ref.CDerOn

end SSA.Marked
