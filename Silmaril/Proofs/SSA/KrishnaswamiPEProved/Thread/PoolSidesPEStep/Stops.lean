module

public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEStepB.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEStep.Actions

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

theorem proof_stop_case (hN : PENames π u u' D σ g) (hI : PEInv π u u' PL PT σ g)
    (hf : FitsAt sem σ g z)
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {Q : Fml}
    (hpool : σ.pool.val t = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p))
    (htk : σ.tok.val t = some Q) (hth : σ.th.val t = some (Q, .running)) (hpQ : p ∈ sem Q)
    (hPL : ∀ ℓ, ℓ ∈ PL₁ ↔ ℓ ∈ PL ∨ (σ.toTbl.thIns t (Q, .stopped p)).lk.val ℓ ≠ σ.lk.val ℓ)
    (hPT : ∀ a, a ∈ PT₁ ↔ a ∈ PT ∨ (σ.toTbl.thIns t (Q, .stopped p)).th.val a ≠ σ.th.val a) :
    PEInv π u u' PL₁ PT₁
        (((σ.withTbl (σ.toTbl.thIns t (Q, .stopped p))).dropThr t).dropTok t) g ∧
      Step M sem (mixCfg π PL PT σ) (π • g) t ∅ ∅
        (mixCfg π PL₁ PT₁
          (((σ.withTbl (σ.toTbl.thIns t (Q, .stopped p))).dropThr t).dropTok t)) := by
  have htD := (Cfg.supports_thr hN.sup hpool).1
  have htu : t ≠ u := by
    by_cases h : t ∈ PT
    · exact fun e => hI.uT (e ▸ h)
    · exact (tok_fix hI htk h).1
  have htu' : t ≠ u' := fun e => hN.u'D (e ▸ htD)
  have hπt := fix_of hN htu htu'
  have hQ : t ∉ PT → π • Q = Q := fun h => (tok_fix hI htk h).2
  have hmix : mixTbl π PL₁ PT₁ (σ.toTbl.thIns t (Q, .stopped p)) =
      (mixTbl π PL PT σ.toTbl).thIns t (Q, .stopped p) :=
    mixTbl_thIns (T := σ.toTbl) hPL hPT hπt (by rw [hth]; simp)
  have hth' : (mixTbl π PL PT σ.toTbl).th.val t = some (Q, .running) := by
    refine (agT fun hn => ⟨hπt, fun e he => ?_⟩).trans hth
    rw [hth] at he
    cases he
    exact thE_fix (hQ hn) (NomSepAlg.smul_emp π)
  constructor
  · have hp := thr_ptok hI hpool
    have hL : PL ⊆ PL₁ := fun ℓ h => (hPL ℓ).2 (Or.inl h)
    have hTT : PT ⊆ PT₁ := fun b h => (hPT b).2 (Or.inl h)
    refine inv_of_changes hI hf hPL hPT (fun ℓ hc => (hc rfl).elim) (fun y hc => ?_)
      (fun ℓ _ hc => (hc rfl).elim) (fun y hn hc => ?_) ?_
    · obtain rfl := eq_of_ins (m := σ.th) hc
      exact ⟨htu, htu'⟩
    · obtain rfl := eq_of_ins (m := σ.th) hc
      refine ⟨fun e he => ?_, fun h => (by rw [hth] at h; cases h)⟩
      rw [hth] at he
      cases he
      exact hQ hn
    refine slot_cases hPL hPT (fun y hy => ?_) (fun y hy => ?_) (fun y hy => (hy rfl).elim)
      (fun h => (h rfl).elim) (fun ℓ hc => (hc rfl).elim) (fun y hc => ?_)
    · obtain rfl := eq_of_del (m := σ.pool) hy
      show PTokOk π u PL₁ PT₁ ((((σ.pool.erase y).val y).map Prod.snd).getD emp)
      rw [FMap.val_erase_self]
      exact PTokOk.emp
    · obtain rfl := eq_of_del (m := σ.tok) hy
      show PTokOk π u PL₁ PT₁ (optTok W y ((σ.tok.erase y).val y))
      rw [FMap.val_erase_self]
      exact PTokOk.emp
    · obtain rfl := eq_of_ins (m := σ.th) hc
      show PTokOk π u PL₁ PT₁ ((((σ.th.insert y (Q, .stopped p)).val y).map
        fun e => e.2.part).getD emp)
      rw [FMap.val_insert_self]
      exact hp.mono hL hTT
  · have hs := Step.stop (M := M) (σ := mixCfg π PL PT σ) (g := π • g) hpool htk hth' hpQ
    have e : mixCfg π PL₁ PT₁
        (((σ.withTbl (σ.toTbl.thIns t (Q, .stopped p))).dropThr t).dropTok t) =
        ((((mixCfg π PL PT σ).withTbl ((mixTbl π PL PT σ.toTbl).thIns t (Q, .stopped p))).dropThr
          t).dropTok t) := by
      rw [← hmix]
      rfl
    rw [e]
    exact hs

theorem proof_stopRest_case (hN : PENames π u u' D σ g) (hI : PEInv π u u' PL PT σ g)
    (hf : FitsAt sem σ g z)
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p r' : Part 𝔸 W Fml} {Q : Fml}
    (hpool : σ.pool.val t = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p))
    (htk : σ.tok.val t = some Q) (hpQ : p ∈ sem Q) (hth : σ.th.val t = none)
    (hjr : Join p σ.rest r')
    (hPL : ∀ ℓ, ℓ ∈ PL₁ ↔ ℓ ∈ PL ∨ σ.lk.val ℓ ≠ σ.lk.val ℓ)
    (hPT : ∀ a, a ∈ PT₁ ↔ a ∈ PT ∨ σ.th.val a ≠ σ.th.val a) :
    PEInv π u u' PL₁ PT₁ (((σ.dropThr t).setRest r').dropTok t) g ∧
      Step M sem (mixCfg π PL PT σ) (π • g) t ∅ ∅
        (mixCfg π PL₁ PT₁ (((σ.dropThr t).setRest r').dropTok t)) := by
  have eL := proof_eq_of_same hPL (fun y h => h rfl)
  have eT := proof_eq_of_same hPT (fun y h => h rfl)
  subst PL₁ PT₁
  have htD := (Cfg.supports_thr hN.sup hpool).1
  have hth' : (mixTbl π PL PT σ.toTbl).th.val t = none := by
    refine (agT fun hn => ⟨fix_of hN (tok_fix hI htk hn).1 (fun e => hN.u'D (e ▸ htD)),
      fun e he => ?_⟩).trans hth
    rw [hth] at he
    cases he
  refine ⟨?_, Step.stopRest (M := M) (σ := mixCfg π PL PT σ) (g := π • g) hpool htk hpQ hth' hjr⟩
  have hp := thr_ptok hI hpool
  have hr : PTokOk π u PL PT σ.rest := hI.pool .rest Cfg.rest_mem_slots trivial
  refine inv_of_changes hI hf hPL hPT (fun ℓ hc => (hc rfl).elim) (fun y hc => (hc rfl).elim)
    (fun ℓ _ hc => (hc rfl).elim) (fun y _ hc => (hc rfl).elim) ?_
  refine slot_cases hPL hPT (fun y hy => ?_) (fun y hy => ?_) (fun y hy => (hy rfl).elim)
    (fun _ => hp.join hr hjr) (fun ℓ hc => (hc rfl).elim) (fun y hc => (hc rfl).elim)
  · obtain rfl := eq_of_del (m := σ.pool) hy
    show PTokOk π u PL PT ((((σ.pool.erase y).val y).map Prod.snd).getD emp)
    rw [FMap.val_erase_self]
    exact PTokOk.emp
  · obtain rfl := eq_of_del (m := σ.tok) hy
    show PTokOk π u PL PT (optTok W y ((σ.tok.erase y).val y))
    rw [FMap.val_erase_self]
    exact PTokOk.emp

theorem proof_ret_case (hI : PEInv π u u' PL PT σ g) (hf : FitsAt sem σ g z) {x : X}
    {p : Part 𝔸 W Fml} (hpool : σ.pool.val t = some (Tree.ret x, p))
    (hPL : ∀ ℓ, ℓ ∈ PL₁ ↔ ℓ ∈ PL ∨ σ.lk.val ℓ ≠ σ.lk.val ℓ)
    (hPT : ∀ a, a ∈ PT₁ ↔ a ∈ PT ∨ σ.th.val a ≠ σ.th.val a) :
    PEInv π u u' PL₁ PT₁ ((σ.dropThr t).putOut t x p) g ∧
      Step M sem (mixCfg π PL PT σ) (π • g) t ∅ ∅
        (mixCfg π PL₁ PT₁ ((σ.dropThr t).putOut t x p)) := by
  have eL := proof_eq_of_same hPL (fun y h => h rfl)
  have eT := proof_eq_of_same hPT (fun y h => h rfl)
  subst PL₁ PT₁
  refine ⟨?_, Step.ret (M := M) (σ := mixCfg π PL PT σ) (g := π • g) hpool⟩
  have hp := thr_ptok hI hpool
  refine inv_of_changes hI hf hPL hPT (fun ℓ hc => (hc rfl).elim) (fun y hc => (hc rfl).elim)
    (fun ℓ _ hc => (hc rfl).elim) (fun y _ hc => (hc rfl).elim) ?_
  refine slot_cases hPL hPT (fun y hy => ?_) (fun y hy => (hy rfl).elim) (fun y hy => ?_)
    (fun h => (h rfl).elim) (fun ℓ hc => (hc rfl).elim) (fun y hc => (hc rfl).elim)
  · obtain rfl := eq_of_del (m := σ.pool) hy
    show PTokOk π u PL PT ((((σ.pool.erase y).val y).map Prod.snd).getD emp)
    rw [FMap.val_erase_self]
    exact PTokOk.emp
  · obtain rfl := eq_of_ins (m := σ.out) hy
    show PTokOk π u PL PT ((((σ.out.insert y (x, p)).val y).map Prod.snd).getD emp)
    rw [FMap.val_insert_self]
    exact hp

end PEStep

open PEStep in
theorem PEInv.proof_step (hP : PEHyp M sem own) {π : FinPerm 𝔸} {u u' : 𝔸}
    {D PL PT PL₁ PT₁ : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml X} {g z z' : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    (hN : PENames π u u' D σ g) (hI : PEInv π u u' PL PT σ g) (hf : FitsAt sem σ g z)
    (hs : Step M sem σ g t B N σ₁) (hB : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1))
    (hsafe : SafeActs M σ) (hu'B : u' ∉ B)
    (hσ₁ : Supports (↑(D ∪ N ∪ supp (𝔸 := 𝔸) z.1) : Set 𝔸) σ₁)
    (hu'₁ : u' ∉ D ∪ N ∪ supp (𝔸 := 𝔸) z.1)
    (hPL : ∀ ℓ, ℓ ∈ PL₁ ↔ ℓ ∈ PL ∨ σ₁.lk.val ℓ ≠ σ.lk.val ℓ)
    (hPT : ∀ a, a ∈ PT₁ ↔ a ∈ PT ∨ σ₁.th.val a ≠ σ.th.val a)
    (hfL : ∀ ℓ, ℓ ∉ PL → σ₁.lk.val ℓ ≠ σ.lk.val ℓ →
      ∀ e, σ.lk.val ℓ = some e → π • e.2.part = e.2.part)
    (hfT : ∀ a, a ∉ PT → σ₁.th.val a ≠ σ.th.val a →
      ∀ e, σ.th.val a = some e → π • e.2.part = e.2.part)
    (hf' : FitsAt sem (mixCfg π PL PT σ) (π • g) z') (hz' : supp (𝔸 := 𝔸) z' ⊆ D ∪ {u'}) :
    PEInv π u u' PL₁ PT₁ σ₁ g ∧
      ∃ N', Step M sem (mixCfg π PL PT σ) (π • g) t B N' (mixCfg π PL₁ PT₁ σ₁) ∧
        N' ⊆ D ∪ N ∪ supp (𝔸 := 𝔸) z.1 ∪ {u'} := by
  have hBD : Disjoint B D := hB.mono_right Finset.subset_union_left
  have hsub : ∀ N₀ : Finset 𝔸, N₀ ⊆ D ∪ N₀ ∪ supp (𝔸 := 𝔸) z.1 ∪ {u'} := fun N₀ x hx => by
    simp [hx]
  cases hs with
  | base hpool he hj hst hj' =>
    exact proof_base_case hP hN hI hf hpool he hj hst hj' hB hsafe hu'B hPL hPT hf' hz'
  | fork hpool hpre hpc hj ha1 ha2 hT hz0 ha3 =>
    obtain ⟨h1, h2⟩ := proof_fork_case hN hI hf hpool hpre hpc hj ha1 ha2 hT hz0 ha3 hB hu'B hPL hPT
      hf' hz'
    exact ⟨h1, _, h2, hsub _⟩
  | stop hpool htk hth hpQ =>
    obtain ⟨h1, h2⟩ := proof_stop_case hN hI hf hpool htk hth hpQ hPL hPT
    exact ⟨h1, _, h2, hsub _⟩
  | stopRest hpool htk hpQ hth hjr =>
    obtain ⟨h1, h2⟩ := proof_stopRest_case hN hI hf hpool htk hpQ hth hjr hPL hPT
    exact ⟨h1, _, h2, hsub _⟩
  | ret hpool =>
    obtain ⟨h1, h2⟩ := proof_ret_case hI hf hpool hPL hPT
    exact ⟨h1, _, h2, hsub _⟩
  | join hpool hT =>
    obtain ⟨h1, h2⟩ := tact_case hN hI hf hpool hT (fun _ _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) hBD hu'B hPL hPT hfL hfT
    exact ⟨h1, _, Step.join hpool h2, hsub _⟩
  | detach hpool hT =>
    obtain ⟨h1, h2⟩ := tact_case hN hI hf hpool hT (fun _ _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) hBD hu'B hPL hPT hfL hfT
    exact ⟨h1, _, Step.detach hpool h2, hsub _⟩
  | newlock hpool hT =>
    obtain ⟨h1, h2⟩ := tact_case hN hI hf hpool hT (fun _ _ h => by cases h)
      (fun _ _ h => by cases h)
      (fun y _ _ h => by cases h; exact Finset.mem_singleton_self _) hBD hu'B hPL hPT hfL hfT
    exact ⟨h1, _, Step.newlock hpool h2, hsub _⟩
  | acquire hpool hT =>
    obtain ⟨h1, h2⟩ := tact_case hN hI hf hpool hT (fun _ _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) hBD hu'B hPL hPT hfL hfT
    exact ⟨h1, _, Step.acquire hpool h2, hsub _⟩
  | release hpool hT =>
    obtain ⟨h1, h2⟩ := tact_case hN hI hf hpool hT (fun _ _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) hBD hu'B hPL hPT hfL hfT
    exact ⟨h1, _, Step.release hpool h2, hsub _⟩
  | destroy hpool hT =>
    obtain ⟨h1, h2⟩ := tact_case hN hI hf hpool hT (fun _ _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) hBD hu'B hPL hPT hfL hfT
    exact ⟨h1, _, Step.destroy hpool h2, hsub _⟩

end SSA.V2d0080c6.SC.Pool
