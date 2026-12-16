module

import Silmaril.SSA.KrishnaswamiMarked.Thms
meta import Lean.Elab.Command

/-! Clients of Neel Krishnaswami's marked calculus at 97309f8. -/

open SSA

-- The constructor belongs to the same indexed type. Erasure computes.
example {Γ : Ctx Marked.Std.sig} {ξ : Comp Γ} {L : Marked.Std.sig.LTy} :
    (Marked.Ref.CTm.stoup : Marked.Ref.CTm (Marked.Std.thr ℤ) Γ ξ L (.lab L)).er =
      ETm.stoup := rfl

-- A lock program is nonblocking for every initial heap.
example (g : Heap ℤ) :
    ¬ (Marked.Std.model ℤ).M.withSched.Blocked (Marked.Std.run2 (𝔸 := ℤ)) g :=
  (Marked.Std.prog2_runs g).2.2

-- Both signatures and the corresponding proofs coexist with older clients.
#check Marked.Ref.CDerOn.soundIn
#check Marked.Ref.CDer.fix_pair_meet
#check Marked.Ref.CTm.CSemRel
#check Marked.RAV.ctxEq_thr_std
#check SSA.RAV.ctxEq_thr_std

open Lean in
run_cmd do
  let env ← getEnv
  if (env.getModuleIdx? `Silmaril.SSA.Krishnaswami599.Thms).isSome then
    throwError "The default import should not depend on the later atomic calculus"
  let some idx := env.getModuleIdx? `Silmaril.SSA.KrishnaswamiMarked.Thms
    | throwError "Missing marked calculus"
  unless env.header.moduleData[idx.toNat]!.constNames.isEmpty do
    throwError "The export module should not introduce new constants"
  for (name, target) in #[(`SSA.Marked.Ref.CTm, ``SSA.Ref.CTm9BA),
    (`SSA.Marked.Ref.CTm.rec, ``SSA.Ref.CTm9BA.rec),
    (`SSA.Marked.Ref.CTm.CSemRel, ``SSA.Ref.CTmD16.CSemRel),
    (`SSA.Marked.Ref.CDerOn, ``SSA.Ref.CDerOn9BA),
    (`SSA.Marked.Ref.EqSem.Sat, ``SSA.Ref.EqSemD16.Sat9BA),
    (`SSA.Marked.Std.heldA_split, ``SSA.Std.heldA_split9BA),
    (`SSA.Marked.RAV.RPoolExitsN, ``SSA.RAV.RPoolExitsN9BA)] do
    unless getAliases env name false == [target] do
      throwError "Expected {name} to resolve to {target}"
