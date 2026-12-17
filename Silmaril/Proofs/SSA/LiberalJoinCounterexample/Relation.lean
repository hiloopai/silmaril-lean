module

public import Silmaril.SSA.LiberalJoinCounterexample.Defs
import Silmaril.Proofs.SSA.LiberalJoinCounterexample.Resources

/-! Namedness and the complete initial relation for Neel Krishnaswami's
orphan-stop example. Independent Silmaril proofs. -/

public section

namespace SSA.LiberalJoinCounterexample.Proofs

open Pool Nom SepAlg
open V2e3b0cdc.SC.Pool (LibJoin LibMg)
open scoped Pointwise ProdAlg

attribute [local instance] resourceAlg

private theorem handle_smul (π : FinPerm ℕ) (c : ℕ) : π • handle c = handle (π c) :=
  smul_hdl π c child

private theorem token_smul (π : FinPerm ℕ) (c t : ℕ) : π • token c t = token (π c) (π t) :=
  smul_runTok π t (orphan c)

private theorem held_smul (π : FinPerm ℕ) (c t : ℕ) : π • held c t = held (π c) (π t) := by
  have h := NomSepAlg.join_smul π (held_join c t)
  rw [handle_smul, token_smul] at h
  exact join_func h (held_join _ _)

private theorem stop_smul (π : FinPerm ℕ) (c t : ℕ) : π • stop c t = stop (π c) (π t) := by
  change MvLbl.node (.stop (π t) (π • handle c)) = _
  rw [handle_smul]
  rfl

theorem named (mark : Bool) : (observer mark).Named ∅ where
  part := by
    rintro π _ (_ | ⟨c, t⟩)
    · exact (NomSepAlg.smul_emp π).symm
    · exact (held_smul π c t).symm
  move := by
    rintro π _ _ _ _ _ _ _ ⟨c, t, ne, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨π c, π t, π.toPerm.injective.ne ne, rfl, Finset.map_empty _, Finset.map_empty _,
      stop_smul π c t, rfl, rfl⟩
  known := by rintro _ _ _ _ _ _ ⟨_, _, _, _, rfl, _⟩; exact Finset.empty_subset _
  made := by
    rintro s _ _ _ _ _ _ _ hq ⟨c, t, _, rfl, rfl, _, rfl, _, rfl⟩
    refine ⟨fun _ _ => rfl, ?_⟩
    intro π fixed
    have e := hq π (fun i hi => fixed i (Finset.mem_union_left _ (Finset.mem_union_left _ hi)))
    change some (π c, π t) = some (c, t) at e
    obtain ⟨hc, ht⟩ := Prod.mk.inj (Option.some.inj e)
    rw [stop_smul, hc, ht]
  fresh := by
    rintro _ _ _ _ _ _ ⟨_, _, _, _, _, _, rfl, _⟩
    exact Finset.empty_subset _

private theorem liberal_named (mark : Bool) : (liberal mark).Named D :=
  SC.Pool.Env.Named.liberal Heap.w1 (Ref.ModelD16.mt_persAct Std.localActD16 Heap.w1)
    (Ref.ModelD16.mt_equivariant Std.equivariantD16) (Ref.ModelD16.mt_noInvent Std.noInventD16 Heap.w1)
    (Std.thrD16 ℕ).sem_smul ((named mark).mono (Finset.empty_subset _)) (fun _ _ _ h => h)

private theorem outside_supported : Supports (↑D : Set ℕ) outside :=
  Cfg.supports_iff.mpr ⟨Tbl.supports_nil, FMap.supports_empty, FMap.supports_empty,
    fun π _ => NomSepAlg.smul_emp π, FMap.supports_empty⟩

private theorem merged_supported : Supports (↑D : Set ℕ) merged := by
  have h0 : 0 ∈ (↑D : Set ℕ) := by simp [D]
  refine Cfg.supports_iff.mpr ⟨?_, ?_, FMap.supports_empty, fun π _ => NomSepAlg.smul_emp π, ?_⟩
  · exact Tbl.supports_iff.mpr ⟨FMap.supports_empty, FMap.supports_single h0 (fun _ _ => rfl)⟩
  · exact FMap.supports_single h0 (fun π _ => Prod.ext (Tree.smul_ret π ()) (NomSepAlg.smul_emp π))
  · exact FMap.supports_single h0 (fun _ _ => rfl)

private theorem state_supported : Supports (↑D : Set ℕ) before.env := by
  intro π hp
  change some (π 0, π 1) = some (0, 1)
  rw [hp 0 (by simp [D]), hp 1 (by simp [D])]

private theorem whole_supported : Supports (↑D : Set ℕ) whole := by
  intro π hp
  have h := NomSepAlg.join_smul π whole_join
  rw [held_smul, smul_runTok, hp 0 (by simp [D]), hp 1 (by simp [D])] at h
  exact join_func h whole_join

theorem freeX :
    ∃ s : Finset ℕ, s ⊆ source.1 ∧ ∅ ⊆ s ∧ Supports (↑s : Set ℕ) outside ∧
      Supports (↑s : Set ℕ) before.pool ∧ Supports (↑s : Set ℕ) before.env ∧ Disjoint s before.free :=
  ⟨D, subset_rfl, Finset.empty_subset _, outside_supported, merged_supported, state_supported,
    Finset.disjoint_empty_right _⟩

theorem privIds : Disjoint before.priv (outside.pool.dom ∪ outside.out.dom) := by
  simp [outside]

private theorem merge : LibMg outside before merged := by
  refine ⟨fun _ => .inr ⟨rfl, rfl⟩, fun _ => .inr ⟨rfl, rfl⟩, fun _ => .inr ⟨rfl, rfl⟩,
    join_emp _, fun _ => (ite_self _).symm, ?_⟩
  intro a
  by_cases eq : a = 0 <;> simp [before, outside, merged, Cfg.one, Tbl.nil, FMap.single, eq]

theorem related (mark : Bool) : LibJoin M sem (observer mark) ∅ 1 source target merged := by
  have st : Supports (↑D : Set ℕ) before :=
    SC.Pool.LibSt.supports_iff.mpr ⟨merged_supported, whole_supported, state_supported,
      Finset.empty_subset _, by simp [before, D]⟩
  refine {
    fixG := fun _ _ => rfl, mg := merge
    pool := (one_smul _ _).symm, env := (one_smul _ _).symm
    fitS := ⟨_, fit_before mark⟩, fitM := ⟨_, fit_merged⟩, libProd := fit_merged.prod
    knownS := ⟨liberal_named mark, outside_supported, st⟩
    knownT := ⟨(named mark).mono (Finset.empty_subset _), merged_supported, state_supported⟩
    free := ⟨D, outside_supported, merged_supported, state_supported, Finset.disjoint_empty_right _⟩
    old := ?_ }
  simp [outside, before, merged, Cfg.one, Tbl.nil]

end SSA.LiberalJoinCounterexample.Proofs
