module

public import Silmaril.SSA.ConcurrentCompleteness.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PoolLaw.Thms

/-! A two-step test for the invariant stored by a pool, using no environment moves. -/

public section

namespace SSA.ConcurrentCompleteness.Proofs

open Nom SepAlg Pool
open scoped ProdAlg

universe u

variable {𝔸 W Fml : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 Fml] {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {R R' : Fml}
  {t : 𝔸} {D : Finset 𝔸}

private theorem allocation_run (hP : Precise sem R) (hr : emp ∈ sem R) (ℓ : 𝔸) (hℓ : ℓ ∉ D) :
    ∃ σ : Cfg 𝔸 S W Fml 𝔸,
      Ends M sem (Pool.Env.still 𝔸 emp) D (Cfg.closed t (allocate R) emp) .unit σ .unit ∧
      σ.lk.val ℓ = some (R, .free emp) ∧
      σ.out.val t = some (ℓ, cell W ℓ (LCell.full false R)) ∧
      ∃ tk : Tok 𝔸 Fml, FitsAt sem σ emp (emp, tk) := by
  let σ : Cfg 𝔸 S W Fml 𝔸 := Cfg.closed t (allocate R) emp
  let T := σ.toTbl.lkIns ℓ (R, .free emp)
  let p := cell W ℓ (LCell.full false R)
  let τ := (σ.withTbl T).setThr t (Tree.ret ℓ) p
  let ρ := (τ.dropThr t).putOut t ℓ p
  have hf : FitsAt sem σ emp emp := fitsAt_closed (join_emp emp)
  have ha : TAct sem σ.toTbl emp (.newlock ℓ R emp) T p :=
    .newlock ℓ R emp hP rfl hr (join_emp emp) (join_comm (join_emp p))
  have h₁ : Step M sem σ emp t {ℓ} {ℓ} τ := .newlock (FMap.val_single_self ..) ha
  have h₂ : Step M sem τ emp t ∅ ∅ ρ := .ret (FMap.val_insert_self ..)
  obtain ⟨z, hz, he⟩ := h₁.fitsAt_fst hf (by
    intro k v κ p' h
    have e := congrArg Prod.fst (Option.some.inj ((FMap.val_single_self ..).symm.trans h))
    exact Sum.inr_ne_inl (congrArg ActSig.Act.kind (Tree.node_act_inj e)))
  obtain ⟨⟨w, tk⟩, ht, he'⟩ := h₂.fitsAt_fst hz (by
    intro k v κ p' h
    have e := congrArg Prod.fst (Option.some.inj ((FMap.val_insert_self ..).symm.trans h))
    exact Tree.ret_ne_node _ _ _ e)
  have hw : w = emp := he'.trans he
  subst w
  have hd : Disjoint {ℓ} (D ∪ supp (𝔸 := 𝔸) (emp : W)) := by
    rw [NomSepAlg.supp_emp, Finset.union_empty]
    exact Finset.disjoint_singleton_left.mpr hℓ
  have run := RunG.step (GStep.mk (D := D) hf h₁ hd)
    (RunG.single (GStep.mk hz h₂ (Finset.disjoint_empty_left _)))
  refine ⟨ρ, ends_still_iff.mpr ⟨?_, _, _, run⟩, FMap.val_insert_self ..,
    FMap.val_insert_self .., tk, ht⟩
  change (((FMap.single t _).insert t _).erase t).dom = ∅
  simp

theorem allocation_ends (hP : Precise sem R) (hr : emp ∈ sem R) (ℓ : 𝔸) (hℓ : ℓ ∉ D) :
    ∃ σ : Cfg 𝔸 S W Fml 𝔸,
      Ends M sem (Pool.Env.still 𝔸 emp) D (Cfg.closed t (allocate R) emp) .unit σ .unit ∧
      σ.lk.val ℓ = some (R, .free emp) := by
  obtain ⟨σ, he, hl, _⟩ := allocation_run (M := M) (t := t) hP hr ℓ hℓ
  exact ⟨σ, he, hl⟩

theorem allocation_exits [∀ k, Nominal 𝔸 (S.Arg k)] (hE : M.Equivariant) (hI : M.NoInvent)
    (hs : SafeRet M sem D (allocate R) emp) (hP : Precise sem R) (hr : emp ∈ sem R)
    (ht : t ∈ D) (ℓ : 𝔸) (hℓ : ℓ ∉ D) :
    M.withSched.ExitsTo (run (St.init (Tree.forget (allocate R)))) emp
      (Res.mk (supp (𝔸 := 𝔸) (ℓ, (emp : W)) \ D) (ℓ, emp)) := by
  obtain ⟨σ, he, _, ho, tk, hf⟩ := allocation_run (M := M) (t := t) hP hr ℓ hℓ
  have hw : supp (𝔸 := 𝔸) (emp : W) ⊆ D := by rw [NomSepAlg.supp_emp]; exact Finset.empty_subset _
  exact (exitsTo_closed_iff_ends hE hI hs (fitsAt_closed (join_emp emp))
    (Finset.empty_subset D) ht hw).mpr ⟨σ, ℓ, _, emp, tk, he, ho, hf, rfl⟩

private theorem first {σ τ : Cfg 𝔸 S W Fml 𝔸} {D' B : Finset 𝔸}
    (hr : RunG M sem emp D σ B D' τ) (hσ : σ.pool.dom = {t}) (hτ : τ.pool.dom = ∅) :
    ∃ N₁ B₁ B₂ G σ₁, Step M sem σ emp t B₁ N₁ σ₁ ∧ RunG M sem emp G σ₁ B₂ D' τ := by
  cases hr with
  | refl => simp [hσ] at hτ
  | step hs hu =>
    cases hs with
    | mk _ h _ =>
      have he := Finset.mem_singleton.mp (hσ ▸ h.mem_pool)
      exact ⟨_, _, _, _, _, he ▸ h, hu⟩

private theorem last {σ τ : Cfg 𝔸 S W Fml 𝔸} {D' B : Finset 𝔸}
    (hr : RunG M sem emp D σ B D' τ) (hσ : σ.pool.dom = ∅) : τ = σ := by
  cases hr with
  | refl => rfl
  | step hs _ =>
    cases hs with
    | mk _ h _ => exact (Finset.notMem_empty _ (hσ ▸ h.mem_pool)).elim

theorem end_formula {σ : Cfg 𝔸 S W Fml 𝔸} {ℓ : 𝔸}
    (he : Ends M sem (Pool.Env.still 𝔸 emp) D (Cfg.closed t (allocate R) emp) .unit σ .unit)
    (hl : σ.lk.val ℓ = some (R', .free emp)) : R = R' := by
  obtain ⟨hσ, _, _, hr⟩ := ends_still_iff.mp he
  obtain ⟨_, _, _, _, τ, hs, hu⟩ := first hr (t := t) rfl hσ
  obtain ⟨a, q, p, T, _, _, hact, rfl⟩ := hs.newlock_inv (FMap.val_single_self ..)
  obtain ⟨_, _, _, _, _, _, rfl⟩ := hact.newlock_inv
  obtain ⟨_, _, _, _, ρ, hs', hu'⟩ := first hu (t := t) (by
    change ((FMap.single t _).insert t _).dom = {t}
    simp) hσ
  obtain ⟨_, _, rfl⟩ := hs'.ret_inv (FMap.val_insert_self ..)
  rw [last hu' (by
    change (((FMap.single t _).insert t _).erase t).dom = ∅
    simp)] at hl
  change (FMap.empty.insert a (R, LockE.free q)).val ℓ = some (R', .free emp) at hl
  by_cases h : ℓ = a
  · subst ℓ
    rw [FMap.val_insert_self] at hl
    exact congrArg Prod.fst (Option.some.inj hl)
  · rw [FMap.val_insert_of_ne _ h] at hl
    cases hl

theorem formula_of_showsLe (hp : Precise sem R) (hr : emp ∈ sem R)
    (h : ShowsLe M sem D (allocate R) (allocate R') emp) : R = R' := by
  obtain ⟨t, _⟩ := Infinite.exists_notMem_finset D
  obtain ⟨ℓ, hℓ⟩ := Infinite.exists_notMem_finset (insert t D)
  obtain ⟨σ, he, hl⟩ := allocation_ends (M := M) (t := t) hp hr ℓ hℓ
  have hs : supp (𝔸 := 𝔸) (emp : Part 𝔸 W Fml) ⊆ insert t D := by
    rw [NomSepAlg.supp_emp]
    exact Finset.empty_subset _
  have he' := h.ends (Pool.Env.still 𝔸 emp) (insert t D) .unit t ⟨FMap.empty, FMap.empty⟩ none
    (Finset.subset_insert ..) (start_still hs (Finset.mem_insert_self ..) hs) (fun _ => rfl)
    ⟨emp, fitsAt_closed (join_emp emp)⟩ σ .unit he
  exact (end_formula he' hl).symm

end SSA.ConcurrentCompleteness.Proofs
