module

import Silmaril.SSA.KrishnaswamiPoolRunsRo.Thms
meta import Lean.Elab.Command

/-! Public clients for Neel Krishnaswami's SC tree laws at
`af4f7fae8de3cde1d5b65c66a659fa9fb9e8be50`. -/

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {p : Part A W F} {c : Tree (thrSigF A F S).R X}

-- No fitting start is required for either implication.
example (w : NomSepAlg.W1 A W) (e : M.Equivariant)
    (s : ∀ (π : FinPerm A) φ r, r ∈ sem φ → π • r ∈ sem (π • φ)) :
    RoR M sem D c p ↔ (∃ x, EquivRet M sem D c (Tree.ret x) p) ∨ EquivRet M sem D c ⊥ p :=
  ⟨RoR.equiv w e s, RoR.of_equiv⟩

-- To rule out bottom it suffices to rule out divergence at one fitting start.
example {E : Env A W F X} [MulAction (FinPerm A) E.Q] {D' : Finset A} {q : E.Q}
    {t : A} {T : Tbl A W F} {o : Option F}
    (ro : RoR M sem D c p) (sub : D ⊆ D') (st : Start E D' T t p o q)
    (fit : Fits sem (Cfg.one T t c p o) (E.part q))
    (nd : ¬ (sys M sem E).Div (D', Cfg.one T t c p o, q)) :
    ∃ x, LeRet M sem D c (Tree.ret x) p :=
  ro.resolve_right (fun h => nd (h.div_of_le_bot sub st fit))

end SSA.Pool

namespace SSA.Designated.SC.Std

open SSA.Designated.Ref

-- At either flag, discharge the tree argument without changing the remaining premises.
example {A : Type} [DecidableEq A] [Infinite A] (hf : PoolForkLawsRuns (thr A) (eff A))
    (he : RoEndsTot (thr A) (eff A)) (hi : PoolInnerLawsRuns (thr A) (ax A)) (b : Bool) :
    (poolEqRuns A).SatOrder (eff A) (ax A) b :=
  satOrder_std_ofTrees hf poolRoLawsTrees_std he hi.ax hi.observeDiscard b

end SSA.Designated.SC.Std

-- All 31 source declarations, including the observer instance, retain their
-- original spellings. The superseded record is outside this import closure.
open Lean in
run_cmd do
  let env ← getEnv
  let root := `Silmaril.SSA.KrishnaswamiPoolRunsRo
  let check (name spelling owner : Name) : Elab.Command.CommandElabM Unit := do
    let some idx := env.getModuleIdxFor? name | throwError "Missing {name}"
    unless env.header.moduleNames[idx.toNat]! == root ++ owner do
      throwError "Unexpected owner of {name}"
    let resolved ← Elab.Command.liftCoreM <| realizeGlobalConstNoOverload (mkIdent spelling)
    unless resolved == name do throwError "{spelling} resolves to {resolved}"
  let groups : List (Name × List Name) := [
    (`Thread.EffRConv.Defs, [`Env.noMv, `Env.noMv.instMulAction, `Env.noMv_no_move]),
    (`Thread.EffRConv.Thms, [
      `Env.Named.noMv, `Start.noMv, `noMv_sreach, `noMv_div, `Move.one_start, `emove_one,
      `LeRet.poolLe_done, `reach_ret_cases, `LeRet.ret_conv, `reach_bot_one, `one_dom_ne,
      `LeRet.div_of_le_bot, `LeRet.bot_conv, `RoR.equiv, `RoR.of_equiv]),
    (`Thread.EffRLaws.Thms, [
      `follow_reach, `prel_one_bind, `done_cont, `LeRet.sreach_bind, `ValidRuns.of_bind_ret,
      `ValidRuns.of_bind_ret_univ, `EquivRet.bind_of_ret, `EquivRet.bind_of_bot,
      `EquivRet.discard_roR, `EquivRet.duplicate_roR, `EquivRet.commute_roR])]
  let mut seen : NameHashSet := {}
  for (owner, names) in groups do
    for n in names do
      check (`SSA.Pool ++ n) (`SSA.SC.Pool ++ n) owner
      seen := seen.insert n
  unless seen.size == 29 do throwError "Expected 29 thread declarations"
  check `SSA.Ref.poolRoLawsTrees `SSA.Designated.Ref.poolRoLawsTrees `Conc.EqPoolRunsRo.Thms
  check `SSA.SC.Std.poolRoLawsTrees_std `SSA.Designated.SC.Std.poolRoLawsTrees_std `Std.EqPoolRunsRo.Thms
  if env.contains `SSA.V3e4adae.Ref.PoolRoLawsTrees then throwError "Historical record in corrected import"
