module

public import Silmaril.SSA.Refinement.Reorder.Boundary.Defs
import Silmaril.SSA.Krishnaswami.Thread.PoolHoles.Thms
import Silmaril.SSA.Krishnaswami.Par.Nest.Thms

/-! Totality in Neel Krishnaswami's fork-past rule. Independent witness
using the SC token machine from *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.Reorder.Boundary

open Pool Nom SepAlg Machine.DetCounter Observations.Examples
open scoped ProdAlg
attribute [local instance] Observations.Examples.parts Observations.Examples.tokens

namespace Proofs

private theorem precise : Precise sem PUnit.unit := fun _ _ _ a b _ _ => a.trans b.symm

private theorem support : Supports (↑(∅ : Finset ℕ) : Set ℕ) early := by
  refine Pool.supports_node_fun (fun _ _ => rfl) ?_ (Finset.Subset.refl ∅)
  intro π _ v
  cases v with
  | inl a =>
    change π • ((⊥ : Program).bind fun _ => Tree.ret PUnit.unit) = ((⊥ : Program).bind fun _ => Tree.ret PUnit.unit)
    rw [Tree.bot_bind, Tree.smul_bot]
  | inr _ => exact Tree.smul_ret π PUnit.unit

private theorem early_domain : NoFault.Domain (mach ℕ) sem (fun _ => ∅) ∅ early owned := by
  apply NoFault.Domain.fork tok_w1 mach_persAct mach_equivariant mach_noInvent sem_equivariant
    support precise ⟨emp, owned, rfl, join_comm (join_emp owned)⟩
  · intro _ _ _ _ _ _
    exact NoFault.Domain.of_safe (Machine.safeD_retRev (fun π _ => Tree.smul_ret π PUnit.unit) (Set.mem_univ _))
  · intro a _ _ _ pp' _ _ _
    change NoFault.Domain _ _ _ _ ((⊥ : Program).bind _) _
    rw [Tree.bot_bind]
    exact NoFault.Domain.of_safe (Machine.safeD_botRev _ _ _ _)

-- Adapt the two-return run of NoFault.Examples by changing only the parent.
theorem child_result :
    Start idle {0, 1} Tbl.nil 0 owned none PUnit.unit ∧
    Fits sem (Cfg.one Tbl.nil 0 early owned none) (idle.part PUnit.unit) ∧
    ∃ B τ, (sys (mach ℕ) sem idle).SReach
      ({0, 1}, Cfg.one Tbl.nil 0 early owned none, .unit) (B, τ, .unit) ∧
      τ.out.val 2 = some (PUnit.unit, emp) := by
  let σ : Config := Cfg.one Tbl.nil 0 early owned none
  have hf : FitsAt sem σ (idle.part PUnit.unit) owned := fitsAt_one (join_emp _)
  have entry : σ.pool.val 0 = some (early, owned) := FMap.val_single_self ..
  refine ⟨(wait_dead (d := early)).1, ⟨_, hf⟩, ?_⟩
  obtain ⟨r, st⟩ := LocalOutcomes.fork_step (M := mach ℕ) (i := 2) hf entry precise (q := emp) rfl
    (join_comm (join_emp owned)) (by change 2 ∉ ({0} : Finset ℕ); decide)
    (by change 2 ∉ (∅ : Finset ℕ); decide) rfl (by change 2 ∉ (∅ : Finset ℕ); decide)
  let τ := (((σ.setThr 2 (Tree.ret PUnit.unit) emp).withTbl
    (σ.toTbl.thIns 2 (PUnit.unit, .running))).setThr 0 ((⊥ : Program).bind fun _ => Tree.ret PUnit.unit) r).setTok 2 PUnit.unit
  have child : τ.pool.val 2 = some (Tree.ret PUnit.unit, emp) := by
    simp [τ, Cfg.setThr, Cfg.withTbl, Cfg.setTok]
  have step : (sys (mach ℕ) sem idle).step ({0, 1}, σ, .unit)
      ({0, 1} ∪ {2} ∪ supp owned.1, τ, .unit) :=
    .mk hf st (by simp [owned, supp_tok])
  obtain ⟨z, hz⟩ := st.fits ⟨_, hf⟩
  exact ⟨_, _, (Relation.ReflTransGen.single step).tail (.mk hz (.ret child)
    (Finset.disjoint_empty_left _)), FMap.val_insert_self ..⟩

theorem fails_without_totality :
    Machine.Acts ((mach ℕ).LocalNode PUnit) (⊥ : Program) ∧
    NoFault.Domain (mach ℕ) sem (fun _ => ∅) ∅ early owned ∧
    NoFault.Domain (mach ℕ) sem (fun _ => ∅) ∅ late owned ∧
    ¬ ShowsFinS (mach ℕ) sem (fun _ => ∅) ∅ early late owned := by
  have safe : (mach ℕ).SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) ∅ late owned := by
    rw [late, Tree.bot_bind]
    exact Machine.safeD_botRev _ _ _ _
  refine ⟨Machine.Acts.bot _, early_domain, NoFault.Domain.of_safe safe, fun h => ?_⟩
  have bound := Outbox.constant h (Outbox.returns_of_safe monotone_const safe)
  obtain ⟨start, fit, _, _, run, out⟩ := child_result
  have bad := (bound idle _ _ _ _ _ (Finset.empty_subset _) start (stopOk_empty _) fit
    _ _ _ run.reach _ _ _ out).1
  cases bad

end Proofs

end SSA.Refinement.Reorder.Boundary
