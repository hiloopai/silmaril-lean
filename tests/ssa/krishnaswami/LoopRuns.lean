module

import Silmaril.SSA.RunCong.Iter.Thms
meta import Lean.Elab.Command

/-!
# SC loops on valid runs

Silmaril clients (2026-12-17) of Neel Krishnaswami's *ssa-v2* proofs at
`5681a2c5c2862dfde90b9e54086289850220bc8f`.
See `docs/ssa/ssa-v2/comparisons/krishnaswami-loop-runs.md`.
-/

namespace SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {N W F A B C Y : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  [Nominal N F] [Nominal N A] [Nominal N B] [Nominal N C] [Nominal N Y] {S : ActSig}
  [∀ k, Nominal N (S.Arg k)] [∀ k, Nominal N (S.Ret k)]
  {M : Machine N S W} {sem : F → Set (Part N W F)} {sd D : Finset N}
  {c d : A → Tree (thrSigF N F S).R (Y ⊕ A)} {J : Finset N → Set (A × Part N W F)}
  {p : Part N W F} {a : A}

-- Use the author's own proof with Silmaril's body predicates.
example (w : NomSepAlg.W1 N W) (m : ∀ x, M.PersAct x) (e : M.Equivariant) (i : M.NoInvent)
    (s : ∀ (π : FinPerm N) φ r, r ∈ sem φ → π • r ∈ sem (π • φ))
    (j : ∀ K L, K ⊆ L → J K ⊆ J L)
    (l : FunSupports (↑sd : Set N) c) (r : FunSupports (↑sd : Set N) d)
    (vl : Iter.BodyValid M sem J sd c) (vr : Iter.BodyValid M sem J sd d)
    (h : Iter.BodyLe M sem J sd c d)
    (hs : sd ⊆ D) (ha : Supports (↑D : Set N) (Tree.ret a : Tree (thrSigF N F S).R A))
    (hp : (a, p) ∈ J D) :
    LeRet M sem D (Tree.dagger c a) (Tree.dagger d a) p :=
  SSA.SC.Pool.LeRet.dagger_runs w m e i s j l r vl vr h hs ha hp

-- Different feedback types. Move the two invariants and supports to the
-- observer's actual reservation before applying either infinite-run lemma.
example {f : B → Tree (thrSigF N F S).R (Y ⊕ B)} {J' : Finset N → Set (B × Part N W F)}
    {K : Set (A × Part N W F)} {l : A → C} {r : B → C} {b : B}
    (H : LoopHypRuns M sem J J' K sd c f l r)
    (hs : sd ⊆ D) (ha : Supports (↑D : Set N) (Tree.ret a : Tree (thrSigF N F S).R A))
    (hb : Supports (↑D : Set N) (Tree.ret b : Tree (thrSigF N F S).R B))
    (hlr : l a = r b) (hp : (a, p) ∈ J D) (hp' : (b, p) ∈ J' D) :
    ShowsInfS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger f b) p where
  divAt := fun _ _ D' _ _ _ _ sub start _ fits q' div =>
    divAt_loop_runs H (hs.trans sub) (ha.mono (Finset.coe_subset.2 sub))
      (hb.mono (Finset.coe_subset.2 sub)) hlr (H.hJ D D' sub hp) (H.hJ' D D' sub hp')
      start fits q' div
  infs := fun _ _ D' _ _ _ _ sub start _ fits inf =>
    infs_loop_runs H (hs.trans sub) (ha.mono (Finset.coe_subset.2 sub))
      (hb.mono (Finset.coe_subset.2 sub)) hlr (H.hJ D D' sub hp) (H.hJ' D D' sub hp')
      start fits inf

end SSA.Pool

-- Check the header owners and the SC exports using ordinary imports.
open Lean in
run_cmd do
  let env ← getEnv
  let checkOwner (name owner : Name) : Elab.Command.CommandElabM Unit := do
    let some idx := env.getModuleIdxFor? name | throwError "Missing {name}"
    unless env.header.moduleNames[idx.toNat]! == owner do
      throwError "Expected {name} in {owner}"
  let checkExport (name owner : Name) : Elab.Command.CommandElabM Unit := do
    let scName := name.replacePrefix `SSA.Pool `SSA.SC.Pool
    let resolved ← Elab.Command.liftCoreM <| realizeGlobalConstNoOverload (mkIdent scName)
    unless resolved == name do throwError "{scName} resolves to {resolved}"
    checkOwner name owner
  let root := `Silmaril.SSA.KrishnaswamiLoopRuns.Thread
  let groups : List (Name × List Name) := [
    (`PoolGuess.Defs, [`NoOut]),
    (`PoolGuess.Thms, [`guess_sim_gone_runs]),
    (`PoolLoopCong4.Defs, [`Gone, `LoopHypRuns, `Env.loopRMulAction]),
    (`PoolLoopCong4.Thms, [
      `validRuns_dagger_lift, `Gone.estep, `Gone.emove, `Gone.reach, `Valid.noOut,
      `LoopHypRuns.mono, `LoopHypRuns.goes_smul, `LoopHypRuns.goes_supports,
      `LoopHypRuns.map_rho_smul, `LoopHypRuns.goesR_smul, `LoopHypRuns.goesR_supports,
      `LoopHypRuns.valid_rounds, `LoopHypRuns.valid_rounds', `LoopHypRuns.valid_dagger,
      `LoopHypRuns.valid_dagger', `LoopHypRuns.valid_rounds_lam, `LoopHypRuns.valid_rounds_rho,
      `loop_prefix_runs, `BdrySound.validL, `BdrySound.soundL_runs, `BdrySound.start_of,
      `BdrySound.named_resume, `BdrySound.named_loop, `BdrySound.named_loopC,
      `BdrySound.named_loopR, `BdrySound.frelL_runs, `BdrySound.prefix_runs, `BdrySound.validR,
      `BdrySound.transfer_runs, `BdrySound.take_runs, `BdrySound.start_runs]),
    (`PoolLoopCong5.Thms, [`bdry_inf_stage_runs, `infs_loop_runs]),
    (`PoolLoopCong6.Thms, [`bdry_div_stage_runs, `divF_loop_runs, `divAt_loop_runs, `LoopHypRuns.same]),
    (`PoolUnif2.Thms, [`UnifHypRev.loopHyp_runs, `UnifHypRev.loopHyp_rev_runs]),
    (`PoolLeRLoopRuns.Thms, [
      `LoopHypRuns.same_runs, `ShowsInfS.dagger_runs, `LeRet.dagger_runs, `EquivRet.dagger_runs])]
  let mut seen : NameHashSet := {}
  for (topic, names) in groups do
    for name in names do
      checkExport (`SSA.Pool ++ name) (root ++ topic)
      seen := seen.insert name
  unless seen.size == 48 do throwError "Expected 48 pool declarations"
  for name in [`reach_both, `inf_both] do
    checkOwner (`SSA.Sys.AgreeM ++ name) (root ++ `PoolGuess.Thms)
  let hyp := `SSA.Pool.LoopHypRuns
  for field in [`mk, `rec] ++ (getStructureFields env hyp).toList do
    checkExport (hyp ++ field) (root ++ `PoolLoopCong4.Defs)
  checkOwner `SSA.Pool.Cfg.one_outD16 `Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLoopCong4.Thms
  checkOwner `SSA.Pool.Step.pool_val_other `Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong6.Thms
  checkOwner `SSA.Pool.ValidRuns.rounds `Silmaril.SSA.RunCong.Interface.PoolLeRLoopRuns.Thms
  checkOwner `SSA.Pool.LoopHypFin `Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolLoopCong4.Defs
  checkOwner `SSA.Pool.LeRet.dagger_runs_of `Silmaril.SSA.RunCong.Interface.PoolLeRLoopRuns.Thms
  checkOwner `SSA.Pool.LeRet.dagger_of_body_runs `Silmaril.SSA.RunCong.Iter.Thms
