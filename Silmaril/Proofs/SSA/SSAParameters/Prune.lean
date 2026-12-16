module

public import Silmaril.SSA.SSAParameters.Prune.Defs
import Silmaril.SSA.SSAParameters.Strengthen.Thms
import Silmaril.SSA.Krishnaswami.Ord.RegRen.Thms

/-! Local equations expose dead jumps before applying Krishnaswami's (DC1). -/

public section

namespace SSA.Parameters.Proofs

variable {S : Sig} {Γ K L D M : Ctx S}

private theorem contract_eqv (r : Rgn S Γ K) : Rgn.Eqv (contract r) r := by
  unfold contract
  split
  · exact (Rgn.let_beta _ _).symm
  · exact (Rgn.letpair_pair _ _ _).symm
  · exact (Rgn.case_inl _ _ _).symm
  · exact (Rgn.case_inr _ _ _).symm
  · exact .refl _

private theorem sweep_eqv (r : Rgn S Γ K) : Rgn.Eqv (sweep r) r := by
  induction r with
  | br => exact .refl _
  | let_ a _ ih => exact (contract_eqv _).trans (.let_congr a ih)
  | letpair a _ ih => exact (contract_eqv _).trans (.letpair_congr a ih)
  | case a _ _ ih it => exact (contract_eqv _).trans (.case_congr a ih it)
  | wh _ _ _ ih iw => exact .wh_congr ih iw

theorem simplify_eqv (n : Nat) (r : Rgn S Γ K) : Rgn.Eqv (simplify n r) r := by
  induction n generalizing r with
  | zero => exact .refl _
  | succ _ ih => exact (ih (sweep r)).trans (sweep_eqv r)

private theorem sec_prefix (N : Ctx S) : PRen.Sec (unprefix (K := K) N) (Ren.appR N) := by
  intro A x y
  refine Var.appCases N (motive := fun x => unprefix N x = some y → Var.appR N y = x) ?_ ?_ x
  · intro z; simp only [unprefix, Var.appCases_appL, reduceCtorEq, false_implies]
  · intro z; simp only [unprefix, Var.appCases_appR, Option.some.injEq]; rintro rfl; rfl

theorem cut_iff (D : Ctx S) (r : Rgn S Γ (D ++ K)) (s : Rgn S Γ K) :
    cut? D r = some s ↔ s.lren (Ren.appR D) = r := by
  have hi : PRen.Inv (Ren.id Γ) (unchanged Γ) := fun _ _ => rfl
  have hs : PRen.Sec (unchanged Γ) (Ren.id Γ) := fun _ _ _ h => (Option.some.inj h).symm
  have hl : PRen.Inv (Ren.appR D) (unprefix (K := K) D) :=
    fun _ x => Var.appCases_appR D _ _ x
  constructor
  · intro h
    simpa only [Rgn.ren_id] using ren_of_pull r _ _ _ _ hs (sec_prefix D) s h
  · rintro rfl
    simpa only [cut?, Rgn.ren_id] using pull_ren s _ _ _ _ hi hl

theorem prune_of_eqv (r : Rgn S Γ (D ++ (M ++ L))) (W : Rgn.LSubst S Γ M (D ++ (M ++ L)))
    (U : Blocks S Γ (M ++ L) D) (s : Rgn S Γ (M ++ L)) (V : Blocks S Γ L M)
    (hr : Rgn.Eqv r (s.lren (Ren.appR D)))
    (hw : ∀ ⦃A⦄ (x : Var M A), Rgn.Eqv (W x) ((V x).lren (Ren.appR D))) :
    Rgn.Eqv (group D M r W U) (.wh M s V) := by
  refine (Rgn.Eqv.wh_congr (hr.lren (Ren.assocInv D)) ?_).trans (Rgn.wh_dc1 s V U)
  intro A x
  refine Var.appCases D (motive := fun x => Rgn.Eqv (Rgn.catBlocks W U x)
    (Rgn.catBlocks (fun _ y => (V y).lren (Ren.appR D)) U x)) ?_ ?_ x
  · intro z; simp only [Rgn.catBlocks, Var.appCases_appL]; exact .refl _
  · intro z; simp only [Rgn.catBlocks, Var.appCases_appR]; exact (hw z).lren _

theorem prune_sound (n : Nat) (D M : Ctx S) (r : Rgn S Γ (D ++ (M ++ L)))
    (W : Rgn.LSubst S Γ M (D ++ (M ++ L))) (U : Blocks S Γ (M ++ L) D)
    (s : Rgn S Γ L) (h : prune? n D M r W = some s) : Rgn.Eqv (group D M r W U) s := by
  simp only [prune?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨t, ht, V, hV, rfl⟩ := h
  refine prune_of_eqv r W U t V ?_ ?_
  · rw [(cut_iff _ _ _).mp ht]
    exact (simplify_eqv n r).symm
  · intro A x
    rw [(cut_iff _ _ _).mp ((gather_iff _ _).mp hV x)]
    exact (simplify_eqv n (W x)).symm

end SSA.Parameters.Proofs
