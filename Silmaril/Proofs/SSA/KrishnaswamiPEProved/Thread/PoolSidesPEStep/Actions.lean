module

public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEStepB.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSidesPEStep.lean
   Revision 2d0080c609ab86c94ceec0991a2a93b69b488fdf. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V2d0080c6.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.Vc314fd3e.SC.Pool
open _root_.SSA.Veacde6ef.SC.Pool
open _root_.SSA.V710257e1.SC.Pool (SafeActs)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {own : W → Finset 𝔸}

namespace PEStep

variable {π : FinPerm 𝔸} {u u' : 𝔸} {D PL PT PL₁ PT₁ : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}
  {g z z' : Part 𝔸 W Fml} {t : 𝔸}

theorem proof_supp_fst_sub (x : Part 𝔸 W Fml) : supp (𝔸 := 𝔸) x.1 ⊆ supp x := by
  obtain ⟨a, b⟩ := x
  rw [supp_prod]
  exact Finset.subset_union_left

theorem proof_eq_of_same
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
    {P P₁ : Finset 𝔸} {ch : 𝔸 → Prop} (hP : ∀ y, y ∈ P₁ ↔ y ∈ P ∨ ch y)
    (h : ∀ y, ¬ ch y) : P₁ = P :=
  Finset.ext fun y => by rw [hP y]; exact or_iff_left (h y)

theorem proof_ptok_snd
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
    [Nominal 𝔸 Fml] {π : FinPerm 𝔸} {u : 𝔸}
    {p : Part 𝔸 W Fml} {h' : W} {PL PT : Finset 𝔸} (hp : PTokOk π u PL PT p) :
    PTokOk π u PL PT (h', p.2) :=
  ⟨hp.hdl, hp.cell, hp.run⟩

theorem proof_base_case (hP : PEHyp M sem own) (hN : PENames π u u' D σ g)
    (hI : PEInv π u u' PL PT σ g) (hf : FitsAt sem σ g z) {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p e z₀ : Part 𝔸 W Fml}
    {B : Finset 𝔸} {b : S.Ret k} {w' h' : W}
    (hpool : σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p))
    (he : BigJoin (σ.part g) (σ.slots.erase (.thr t)) e) (hj : Join p e z₀)
    (hst : M.ActStep ⟨k, v⟩ z₀.1 B b w') (hj' : Join h' e.1 w')
    (hB : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1)) (hsafe : SafeActs M σ) (hu'B : u' ∉ B)
    (hPL : ∀ ℓ, ℓ ∈ PL₁ ↔ ℓ ∈ PL ∨ (σ.setThr t (κ b) (h', p.2)).lk.val ℓ ≠ σ.lk.val ℓ)
    (hPT : ∀ a, a ∈ PT₁ ↔ a ∈ PT ∨ (σ.setThr t (κ b) (h', p.2)).th.val a ≠ σ.th.val a)
    (hf' : FitsAt sem (mixCfg π PL PT σ) (π • g) z') (hz' : supp (𝔸 := 𝔸) z' ⊆ D ∪ {u'}) :
    PEInv π u u' PL₁ PT₁ (σ.setThr t (κ b) (h', p.2)) g ∧
      ∃ N', Step M sem (mixCfg π PL PT σ) (π • g) t B N'
          (mixCfg π PL₁ PT₁ (σ.setThr t (κ b) (h', p.2))) ∧
        N' ⊆ D ∪ (supp (𝔸 := 𝔸) z₀.1 ∪ supp (𝔸 := 𝔸) (b, w')) ∪ supp (𝔸 := 𝔸) z.1 ∪ {u'} := by
  have eL := proof_eq_of_same hPL (fun y h => h rfl)
  have eT := proof_eq_of_same hPT (fun y h => h rfl)
  subst PL₁ PT₁
  have hW := hP.w1
  have hPW := part_W1 (Fml := Fml) hW
  have hmem : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some hpool)
  have hz0 : z₀ = z :=
    BigJoin.func (BigJoin.of_take hmem he (by rwa [Cfg.part_thr_of hpool])) hf.prod
  subst hz0
  have hBD : Disjoint B D := hB.mono_right Finset.subset_union_left
  have hpool' : (mixCfg π PL PT σ).pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p) := hpool
  have hmem' : Slot.thr t ∈ (mixCfg π PL PT σ).slots :=
    Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some hpool')
  obtain ⟨e', he', hj2⟩ := hf'.prod.take hmem'
  rw [Cfg.part_thr_of hpool'] at hj2
  obtain ⟨O, hstep, hmemO, hsub, hdis⟩ := hst
  have ha : Disjoint B (supp (𝔸 := 𝔸) (⟨k, v⟩ : S.Act)) := by
    have h1 := supp_subset (Tree.supports_node_act (Cfg.supports_thr hN.sup hpool).2.1)
    rw [ActSig.supp_act] at h1
    rw [ActSig.supp_act]
    exact hBD.mono_right h1
  have hBz' : Disjoint B (D ∪ {u'}) :=
    Finset.disjoint_union_right.2 ⟨hBD, Finset.disjoint_singleton_right.2 hu'B⟩
  have hz'e : supp (𝔸 := 𝔸) e' ⊆ D ∪ {u'} := by
    refine Finset.Subset.trans ?_ hz'
    rw [hPW _ _ _ hj2]
    exact Finset.subset_union_right
  have hz'1 : supp (𝔸 := 𝔸) z'.1 ⊆ D ∪ {u'} := (proof_supp_fst_sub z').trans hz'
  have he'D : Disjoint B (supp (𝔸 := 𝔸) e'.1) :=
    hBz'.mono_right ((proof_supp_fst_sub e').trans hz'e)
  obtain ⟨w₂', O₂, hj3, hstep2, hmem2⟩ :=
    (hP.loc ⟨k, v⟩).move (hsafe t k v κ p hpool) (part_join_iff.1 hj).1 hstep hmemO hsub ha hdis
      hj' (part_join_iff.1 hj2).1 he'D
  have hsupw' := hW _ _ _ hj'
  have hsupz := hW _ _ _ (part_join_iff.1 hj).1
  have hsupw₂ := hW _ _ _ hj3
  have hsub2 : B ⊆ supp (𝔸 := 𝔸) (b, w₂') := by
    intro x hx
    have h1 := hsub hx
    rw [supp_prod, hsupw'] at h1
    rw [supp_prod, hsupw₂]
    simp only [Finset.mem_union] at h1 ⊢
    rcases h1 with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact (Finset.disjoint_left.1 hdis hx (by rw [hsupz]; exact Finset.mem_union_right _ h1)).elim
  have hdis2 : Disjoint B (supp (𝔸 := 𝔸) z'.1) := hBz'.mono_right hz'1
  refine ⟨?_, supp (𝔸 := 𝔸) z'.1 ∪ supp (𝔸 := 𝔸) (b, w₂'),
    Step.base hpool' he' hj2 ⟨O₂, hstep2, hmem2, hsub2, hdis2⟩ hj3, ?_⟩
  · have hp := thr_ptok hI hpool
    refine inv_of_changes hI hf hPL hPT
      (fun ℓ hc => (hc rfl).elim) (fun a hc => (hc rfl).elim) (fun ℓ _ hc => (hc rfl).elim)
      (fun a _ hc => (hc rfl).elim) ?_
    refine slot_cases hPL hPT (fun a ha => ?_)
      (fun a ha => (ha rfl).elim) (fun a ha => (ha rfl).elim) (fun ha => (ha rfl).elim)
      (fun ℓ hc => (hc rfl).elim) (fun a hc => (hc rfl).elim)
    by_cases hat : a = t
    · subst hat
      rw [Cfg.part_setThr, Function.update_self]
      exact proof_ptok_snd hp
    · exact (ha (by simp [Cfg.setThr, hat])).elim
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_singleton] at hx ⊢
    rcases hx with hx | hx
    · have := hz'1 hx
      simp only [Finset.mem_union, Finset.mem_singleton] at this
      tauto
    · rw [supp_prod, hsupw₂] at hx
      simp only [Finset.mem_union] at hx
      rcases hx with hx | hx | hx
      · left; left; right; right; rw [supp_prod]; exact Finset.mem_union_left _ hx
      · left; left; right; right; rw [supp_prod, hsupw']
        exact Finset.mem_union_right _ (Finset.mem_union_left _ hx)
      · have := hz'e ((proof_supp_fst_sub e') hx)
        simp only [Finset.mem_union, Finset.mem_singleton] at this
        tauto

theorem proof_fork_case (hN : PENames π u u' D σ g) (hI : PEInv π u u' PL PT σ g)
    (hf : FitsAt sem σ g z) {P Q : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p pc pp pp' z₀ : Part 𝔸 W Fml} {a : 𝔸} {T' : Tbl 𝔸 W Fml}
    (hpool : σ.pool.val t = some (Tree.node ⟨.inr .fork, (P, Q)⟩ κ, p)) (hpre : Precise sem P)
    (hpc : pc ∈ sem P) (hj : Join pc pp p) (ha1 : a ∉ σ.pool.dom) (ha2 : a ∉ σ.out.dom)
    (hT : TAct sem σ.toTbl pp (.fork a Q) T' pp') (hz0 : BigJoin (σ.part g) σ.slots z₀)
    (ha3 : a ∉ z₀.2.2.2.dom)
    (hB : Disjoint {a} (D ∪ supp (𝔸 := 𝔸) z.1)) (hu'B : u' ∉ ({a} : Finset 𝔸))
    (hPL : ∀ ℓ, ℓ ∈ PL₁ ↔ ℓ ∈ PL ∨ T'.lk.val ℓ ≠ σ.lk.val ℓ)
    (hPT : ∀ b, b ∈ PT₁ ↔ b ∈ PT ∨ T'.th.val b ≠ σ.th.val b)
    (hf' : FitsAt sem (mixCfg π PL PT σ) (π • g) z') (hz' : supp (𝔸 := 𝔸) z' ⊆ D ∪ {u'}) :
    PEInv π u u' PL₁ PT₁ ((((σ.setThr a (κ (Sum.inr PUnit.unit)) pc).withTbl T').setThr t
        (κ (Sum.inl a)) pp').setTok a Q) g ∧
      Step M sem (mixCfg π PL PT σ) (π • g) t {a} {a}
        (mixCfg π PL₁ PT₁ ((((σ.setThr a (κ (Sum.inr PUnit.unit)) pc).withTbl T').setThr t
          (κ (Sum.inl a)) pp').setTok a Q)) := by
  have hz0' : z₀ = z := BigJoin.func hz0 hf.prod
  subst hz0'
  have haD : a ∉ D := fun h =>
    Finset.disjoint_left.1 hB (Finset.mem_singleton_self a) (Finset.mem_union_left _ h)
  have hau : a ≠ u := fun h => haD (h ▸ hN.uD)
  have hau' : a ≠ u' := fun h => hu'B (by rw [← h]; exact Finset.mem_singleton_self a)
  have hπa : π a = a := fix_of hN hau hau'
  have hta : t ≠ a := fun h => ha1 (h ▸ FMap.mem_dom_of_eq_some hpool)
  cases hT with
  | fork _ _ hn hj' =>
  have hc : (σ.toTbl.thIns a (Q, .running)).th.val a ≠ σ.th.val a := by simp [Tbl.thIns, hn]
  have haPT : a ∈ PT₁ := (hPT a).2 (Or.inr hc)
  have hmix : mixTbl π PL₁ PT₁ (σ.toTbl.thIns a (Q, .running)) =
      (mixTbl π PL PT σ.toTbl).thIns a (Q, .running) :=
    mixTbl_thIns (T := σ.toTbl) hPL hPT hπa (by rw [hn]; simp)
  have hna : (mixTbl π PL PT σ.toTbl).th.val a = none :=
    (agT (fun _ => ⟨hπa, fun e he => by rw [hn] at he; cases he⟩)).trans hn
  have ha3' : a ∉ z'.2.2.2.dom := fun h => by
    have h1 := hz' ((supp_tok_sub z').2.2 (FMap.dom_subset_supp _ h))
    rw [Finset.mem_union, Finset.mem_singleton] at h1
    exact h1.elim haD hau'
  constructor
  · have hp := thr_ptok hI hpool
    have hL : PL ⊆ PL₁ := fun ℓ h => (hPL ℓ).2 (Or.inl h)
    have hTT : PT ⊆ PT₁ := fun b h => (hPT b).2 (Or.inl h)
    refine inv_of_changes hI hf hPL hPT (fun ℓ hc => (hc rfl).elim) (fun y hc => ?_)
      (fun ℓ _ hc => (hc rfl).elim) (fun y _ hc => ?_) ?_
    · obtain rfl := eq_of_ins (m := σ.th) hc
      exact ⟨hau, hau'⟩
    · obtain rfl := eq_of_ins (m := σ.th) hc
      exact ⟨fun e he => (by rw [hn] at he; cases he), fun _ => FMap.val_eq_none ha3⟩
    refine slot_cases hPL hPT (fun y hy => ?_) (fun y hy => ?_) (fun y hy => (hy rfl).elim)
      (fun h => (h rfl).elim) (fun ℓ hc => (hc rfl).elim) (fun y hc => ?_)
    · by_cases hyt : y = t
      · subst hyt
        simp only [Cfg.part, Cfg.setTok, Cfg.setThr, Cfg.withTbl, FMap.val_insert_self,
          Option.map_some, Option.getD_some]
        exact ((hp.right hj).mono hL hTT).join (ptok_hdl haPT) hj'
      · by_cases hya : y = a
        · subst hya
          simp only [Cfg.part, Cfg.setTok, Cfg.setThr, Cfg.withTbl, FMap.val_insert_of_ne _ hyt,
            FMap.val_insert_self, Option.map_some, Option.getD_some]
          exact (hp.left hj).mono hL hTT
        · exact (hy (by simp [Cfg.setTok, Cfg.setThr, Cfg.withTbl, hyt, hya])).elim
    · by_cases hya : y = a
      · subst hya
        show PTokOk π u PL₁ PT₁ (optTok W y ((σ.tok.insert y Q).val y))
        rw [FMap.val_insert_self, optTok_some]
        exact ptok_runTok haPT
      · exact (hy (by simp [Cfg.setTok, Cfg.setThr, Cfg.withTbl, hya])).elim
    · obtain rfl := eq_of_ins (m := σ.th) hc
      show PTokOk π u PL₁ PT₁ ((((σ.th.insert y (Q, .running)).val y).map
        fun e => e.2.part).getD emp)
      rw [FMap.val_insert_self]
      exact PTokOk.emp
  · have hs := Step.fork (M := M) (σ := mixCfg π PL PT σ) (g := π • g) hpool hpre hpc hj ha1
      ha2 (TAct.fork a Q hna hj') hf'.prod ha3'
    have e : mixCfg π PL₁ PT₁ ((((σ.setThr a (κ (Sum.inr PUnit.unit)) pc).withTbl
        (σ.toTbl.thIns a (Q, .running))).setThr t (κ (Sum.inl a)) pp').setTok a Q) =
        (((((mixCfg π PL PT σ).setThr a (κ (Sum.inr PUnit.unit)) pc).withTbl
        ((mixTbl π PL PT σ.toTbl).thIns a (Q, .running))).setThr t (κ (Sum.inl a)) pp').setTok
          a Q) := by
      rw [← hmix]
      rfl
    rw [e]
    exact hs

end PEStep

end SSA.V2d0080c6.SC.Pool
