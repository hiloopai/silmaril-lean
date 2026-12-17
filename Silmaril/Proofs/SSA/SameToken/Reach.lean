module

public import Silmaril.SSA.SameToken.Reach.Defs
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnbridgeNode.Thms
public import Silmaril.SSA.SameToken.Read.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.HeapAlongSteps.Thms

/-! **Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/total-runs.md` §4 (O1)(c),
revision `95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`.
Independent Silmaril proofs at a common obligation token. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Pool.SameToken.Example.Proofs

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg TotalBounds
open scoped Pointwise ProdAlg

noncomputable section

variable {ℓ a t : ℕ}

private local instance : SepAlg (Part ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ

/-- Neither address is hard-coded in the initializing tree. -/
theorem allocateProbe_supported (i : ℕ) : Supports (∅ : Set ℕ) (allocateProbe i) := by
  intro π _
  unfold allocateProbe
  refine (Tree.smul_node_mk (S := thrSigF ℕ T.Fml (model ℕ).sig) π _ _ _).trans ?_
  refine node_congr rfl fun a => ?_
  change ℕ at a
  refine (Tree.smul_node_mk (S := thrSigF ℕ T.Fml (model ℕ).sig) π _ _ _).trans ?_
  refine node_congr ?_ fun ℓ => ?_
  · change protects (π • (π⁻¹ • (a : ℕ))) (.num i) = protects a (.num i)
    rw [smul_inv_smul]
  · change ℕ at ℓ
    have eq := region.den_smul π ((((), π⁻¹ • (a : ℕ)), π⁻¹ • (ℓ : ℕ)))
    change π • region.den _ = region.den (((), π • (π⁻¹ • (a : ℕ))), π • (π⁻¹ • (ℓ : ℕ))) at eq
    rw [smul_inv_smul, smul_inv_smul] at eq
    exact (congrArg (fun c : T.Tr ((model ℕ).lab K) => π • c)
      (region_den (π⁻¹ • ℓ) (π⁻¹ • a)).symm).trans (eq.trans (region_den ℓ a))

/-- Two actual solo steps from the empty closed SC pool reach the
physical input. Pool states carry no logical ceiling. -/
theorem reachable (i : ℕ) (fa : a ≠ t) (fl : ℓ ≠ t) (sep : ℓ ≠ a) :
    let E := Env.still ((model ℕ).lab K) (SSA.Std.statePart (emp : Heap ℕ))
    let first := Cfg.closed t (allocateProbe i) (SSA.Std.statePart (emp : Heap ℕ))
    let last := Cfg.one (table ℓ a i) t (probe ℓ a) (input ℓ a (.obs 0 ∅) (.num i)).1 none
    Start E {t} Tbl.nil t (SSA.Std.statePart emp) none PUnit.unit ∧ Fits T.sem first (E.part PUnit.unit) ∧
      (sys (model ℕ).Mt T.sem E).SReach ({t}, first, PUnit.unit) ({ℓ, a, t}, last, PUnit.unit) ∧
      Fits T.sem last (E.part PUnit.unit) := by
  intro E first last
  let w := Heap.single a (Val.num i)
  let p := SSA.Std.statePart w
  let mid : Cfg ℕ (model ℕ).sig (Heap ℕ) T.Fml ((model ℕ).lab K) :=
    Cfg.closed t (newlockN (protects a (.num i)) (fun ℓ => probe ℓ a)) p
  have start : Start E {t} Tbl.nil t (SSA.Std.statePart emp) none PUnit.unit := by
    have sub : supp (emp : Part ℕ (Heap ℕ) T.Fml) ⊆ {t} := by rw [NomSepAlg.supp_emp]; simp
    exact start_still sub (Finset.mem_singleton_self t) sub
  have f₀ : FitsAt T.sem first emp emp := fitsAt_closed (join_emp _)
  have f₁ : FitsAt T.sem mid emp p := fitsAt_closed (join_emp _)
  have hw : supp (𝔸 := ℕ) w = {a} := by rw [Heap.supp_single, Val.supp_num]; rfl
  have act : (model ℕ).Mt.ActStep (allocA (.num i)) emp {a} a w := by
    have h := (step_alloc_iff (v := .num i) (w := emp) (B := {a}) (x := a) (w' := w)).mpr
      ⟨rfl, by rw [NomSepAlg.supp_emp]; simp, by rw [Val.supp_num]; simp, rfl⟩
    obtain ⟨U, b, hU, hb, sub, _, fresh, e⟩ := Machine.step_op_iff.mp h
    obtain rfl := Tree.ret_inj e
    exact ⟨U, hU, hb, sub, fresh⟩
  have ht : first.pool.val t = some (allocateProbe i, emp) := FMap.val_single_self ..
  obtain ⟨r, hr, j⟩ := Cfg.take_thr f₀.prod ht
  obtain rfl := join_cancel (join_comm j) (join_emp emp)
  have step₀ := Step.base (sem := T.sem) ht hr j act (join_emp w)
  have eq₀ : first.setThr t (newlockN (protects a (.num i)) (fun ℓ => probe ℓ a)) p = mid :=
    Cfg.one_setThr' Tbl.nil _ _ _ _ _ none
  have alloc : EStep (model ℕ).Mt T.sem E.part ({t}, first, PUnit.unit) ({a, t}, mid, PUnit.unit) := by
    have r := EStep.mk (part := E.part) (q := PUnit.unit) (D := {t}) f₀ step₀
      (by change Disjoint {a} ({t} ∪ supp (emp : Heap ℕ)); simp [NomSepAlg.supp_emp, fa])
    change EStep _ _ _ _ ({t} ∪ (supp (emp : Heap ℕ) ∪ supp (a, w)) ∪ supp (emp : Heap ℕ),
      first.setThr t _ p, _) at r
    rw [eq₀, NomSepAlg.supp_emp, supp_prod, supp_name, hw, Finset.union_self, Finset.empty_union,
      Finset.union_empty, Finset.union_comm] at r
    exact r
  have h₁ : mid.pool.val t = some (newlockN (protects a (.num i)) (fun ℓ => probe ℓ a), p) :=
    FMap.val_single_self ..
  have step₁ := Step.newlock (M := (model ℕ).Mt) (g := emp) h₁
    (TAct.newlock (sem := T.sem) (T := Tbl.nil) ℓ _ p (thr_precise _) rfl rfl
      (join_emp p) (join_comm (join_emp _)))
  have eq₁ : (mid.withTbl (table ℓ a i)).setThr t (probe ℓ a) (input ℓ a (.obs 0 ∅) (.num i)).1 = last :=
    one_setThr ..
  have lock : EStep (model ℕ).Mt T.sem E.part ({a, t}, mid, PUnit.unit) ({ℓ, a, t}, last, PUnit.unit) := by
    have r := EStep.mk (part := E.part) (q := PUnit.unit) (D := {a, t}) f₁ step₁
      (by change Disjoint {ℓ} ({a, t} ∪ supp w); simp [hw, fl, sep])
    change EStep _ _ _ _ ({a, t} ∪ {ℓ} ∪ supp w,
      (mid.withTbl (table ℓ a i)).setThr t (probe ℓ a) (input ℓ a (.obs 0 ∅) (.num i)).1, _) at r
    rw [eq₁, hw, show ({a,t} : Finset ℕ) ∪ {ℓ} ∪ {a} = {ℓ, a, t} by ext; simp; tauto] at r
    exact r
  refine ⟨start, ⟨_, f₀⟩, (Relation.ReflTransGen.single alloc).tail lock, ?_⟩
  rw [← eq₁]
  exact step₁.fits ⟨_, f₁⟩

end
end SSA.Pool.SameToken.Example.Proofs
