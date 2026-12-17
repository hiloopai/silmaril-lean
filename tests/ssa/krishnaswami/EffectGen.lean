module

import Silmaril.SSA.KrishnaswamiEffectGen.Thms
meta import Lean.Elab.Command

/-!
# Clients of Neel Krishnaswami's SC run effects

*ssa-v2*, `notes/concurrent/invariant-safety.md` §7,
through `34af351999ebc09302b5b98103b3078a7c7ba77e`.
Silmaril clients, 2026-12-17.
-/

namespace SSA.Std
open Pool Nom SepAlg Ref
open scoped Pointwise ProdAlg
noncomputable section

private abbrev M := (modelD16 ℕ).Mt
private abbrev sem := (thrD16 ℕ).sem
private abbrev R := (thrSigF ℕ (Fml ℕ) (modelD16 ℕ).sig).R
private abbrev body (_ : Unit) : Tree R (Unit ⊕ Unit) := Tree.ret (Sum.inr ())

-- On the standard heap, endless silent feedback satisfies both effect rules.
-- Nonblocking and read-only do not guarantee termination.
example (D : Finset ℕ) (p : Part ℕ (Heap ℕ) (Fml ℕ)) :
    NbR M sem (fun _ => ∅) D (Tree.dagger body ()) p ∧
    RoR M sem D (Tree.dagger body ()) p ∧ Tree.dagger body () = ⊥ := by
  have hM : ∀ a, M.PersAct a := ModelD16.mt_persAct localActD16 Heap.w1
  have hE : M.Equivariant := ModelD16.mt_equivariant equivariantD16
  have hI : M.NoInvent := ModelD16.mt_noInvent noInventD16 Heap.w1
  have hx (K : Finset ℕ) : Supports (↑K : Set ℕ) (Tree.ret () : Tree R Unit) :=
    fun π _ => Tree.smul_ret π _
  have hs (K : Finset ℕ) : Supports (↑K : Set ℕ) (body ()) :=
    Machine.supports_ret_inr.2 (hx K)
  have hf : FunSupports (↑D : Set ℕ) body := fun π fix _ => hs D π fix
  refine ⟨?_, ?_, ?_⟩
  · exact SSA.SC.Pool.NbR.dagger (J := fun _ => Set.univ)
      Heap.w1 hM hE hI (thrD16 ℕ).sem_smul (fun _ _ _ => subset_rfl) hf
      (fun K _ _ _ _ _ => ValidRuns.ret (hs K) (fun _ _ => trivial))
      (fun K _ q _ _ _ => NbR.ret _ K _ q) (Finset.Subset.refl _) (hx D) trivial
  · exact SSA.SC.Pool.RoR.dagger (Inv := fun _ => True)
      Heap.w1 hM hE hI (thrD16 ℕ).sem_smul hf (Finset.Subset.refl _)
      (fun _ _ _ => Or.inl ⟨_, LeR.refl (ValidRuns.ret (hs D) (fun _ _ => trivial))⟩)
      (fun _ _ _ _ _ _ => trivial) (Machine.supported_ret_subset (hx D)) trivial
  · by_contra h
    obtain ⟨_, _, noFeedback, _⟩ := Tree.dagger_ne_bot h
    exact noFeedback () rfl

end
end SSA.Std

-- The change in the proof of fork preserves its entire type.
example : @SSA.SC.CEffRegR.fork = @SSA.SC.CEffRegR.fork_d3fc := rfl

-- Account for the new declarations in the six topics. The definitions and
-- theorems reused from the earlier release should keep their previous owners.
open Lean in
run_cmd do
  let env ← getEnv
  let checkBinding (spelling target owner : Name) : Elab.Command.CommandElabM Unit := do
    let actual ← Elab.Command.liftCoreM <| realizeGlobalConstNoOverload (mkIdent spelling)
    unless actual == target do throwError "{spelling} resolves to {actual}"
    let some idx := env.getModuleIdxFor? actual | throwError "Unknown declaration {actual}"
    unless env.header.moduleNames[idx.toNat]! == owner do
      throwError "{actual} does not belong to {owner}"
  let root := `Silmaril.SSA.KrishnaswamiEffectGen
  let groups : List (Name × Name × Name × List Name) := [
    (`Thread.EffRBind.Defs, `SSA.SC.Pool, `SSA.Pool, [`AllOp, `AllOpAt]),
    (`Thread.EffRBind.Thms, `SSA.SC.Pool, `SSA.Pool, [
      `AllOp.tr, `AllOp.reach, `AllOpAt.tr, `not_held_of_full, `Step.stop_pool,
      `NbR.thrOp, `NbR.acquireFull, `NbR.stopNode, `NbR.rounds, `NbR.cutOff, `NbR.dagger]),
    (`Thread.EffRLoop.Defs, `SSA.SC.Pool, `SSA.Pool, [`roBody]),
    (`Thread.EffRLoop.Thms, `SSA.SC.Pool, `SSA.Pool, [
      `dagger_ret_or_bot, `roBody_cases, `roBody_funSupports, `RoR.dagger]),
    (`Conc.EffOrderGen.Defs, `SSA.SC, `SSA.Designated.SC, [`DetSeq]),
    (`Conc.EffOrderGen.Thms, `SSA.Ref, `SSA.Designated.Ref, [
      `effR_stepK, `supports_postX, `effAtR_thrNode]),
    (`Conc.EffOrderGen.Thms, `SSA.SC, `SSA.Designated.SC, [
      `unitR_bind, `EffAtR.bindS, `CEffLabR.sletS, `CEffRegR.sletS, `CEffRegR.op,
      `CEffRegR.opFresh, `CEffRegR.observe, `EffAtR.forget, `CEffRegR.ex, `CEffLabR.ex,
      `CEffRegR.detach, `CEffRegR.newlock, `CEffRegR.destroy, `CEffRegR.release,
      `CEffRegR.fork_d3fc, `CEffRegR.forkOf, `CEffRegR.fork, `CEffRegR.forkObs]),
    (`Conc.EffOrderFix.Defs, `SSA.SC, `SSA.Designated.SC, [`DetLoop]),
    (`Conc.EffOrderFix.Thms, `SSA.SC, `SSA.Designated.SC, [`CEffLabR.fix, `CEffLabR.fixTotal]),
    (`Conc.SoundOrder.Defs, `SSA.Ref, `SSA.Designated.Ref, [`CJudg.EffR]),
    (`Conc.SoundOrder.Thms, `SSA.Ref, `SSA.RunOrder.Ref, [
      `CDerOn.effR, `CDerOn.reg_effR, `CDerOn.lab_effR]),
    (`Std.SoundOrder.Thms, `SSA.SC.Std, `SSA.Designated.SC.Std, [
      `CDerOn.reg_effR_std, `CDerOn.lab_effR_std])]
  let mut seen : NameHashSet := {}
  for (topic, src, dst, names) in groups do
    for name in names do
      checkBinding (src ++ name) (dst ++ name) (root ++ topic)
      seen := seen.insert (dst ++ name)
  unless seen.size == 49 do throwError "Expected 48 new bindings and the original fork proof"
  let prev := `Silmaril.SSA.KrishnaswamiRunEffects
  checkBinding `SSA.SC.Pool.NbR.bind `SSA.Pool.NbR.bind (prev ++ `Thread.EffRBind.Thms)
  checkBinding `SSA.SC.EffAtR.bind `SSA.Designated.SC.EffAtR.bind (prev ++ `Conc.EffOrderRules.Thms)
  checkBinding `SSA.SC.Std.CDerOn.effR_std `SSA.Designated.SC.Std.CDerOn.effR_std
    (prev ++ `Std.EffOrder.Thms)
