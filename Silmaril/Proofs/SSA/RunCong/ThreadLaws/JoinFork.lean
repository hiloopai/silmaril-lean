module

public import Silmaril.Proofs.SSA.RunCong.ThreadLaws.Common
public import Silmaril.SSA.KrishnaswamiStageOps.Thread.PoolLawForkJoinR.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolUnframe.Thms

/-!
Adaptations of Krishnaswami’s PoolForkJoin, PoolLawForkJoin and PoolLawForkJoinR.
Run the fork first, then unframe each body step using the actual child's permissions.

Neel Krishnaswami, *ssa-v2*, notes/concurrent/refinement.md §4.15, row 9,
at 212a869c4e9041f8e76f2ae708ad5dfabe25f039. New Silmaril proofs, 17 December 2026.
-/

public section

universe u

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}

section Body

variable {a t : 𝔸} {Q : Fml} {σ σ' τ τ' : Cfg 𝔸 S W Fml X}
  {B N : Finset 𝔸} {g z' pp pp' px ps : Part 𝔸 W Fml}
  {Z : Type u} {x : Tree (thrSigF 𝔸 Fml S).R Z}
  {ct : Tree (thrSigF 𝔸 Fml S).R X}

private theorem FJThr.step_body_head {k k' : Z → Tree (thrSigF 𝔸 Fml S).R X}
    (h : FJThr a t Q (Tree.bind x k) ct (Tree.bind x k') pp pp' px ps σ τ)
    (hx : Tree.ChildStops x)
    (hnr : ∀ v, x ≠ Tree.ret v) (hns : ∀ κ, x ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ)
    (hF : FitsAt sem τ g z') (hs : Step M sem σ g t B N σ') (haB : a ∉ B)
    {Da : Finset 𝔸} (hsa : RunHead M sem Da (Tree.bind x k') px)
    (hd : Disjoint B Da) :
    ∃ (τ' : Cfg 𝔸 S W Fml X) (α : (thrSigF 𝔸 Fml S).Act)
      (κ : (thrSigF 𝔸 Fml S).R α → Tree (thrSigF 𝔸 Fml S).R Z) (b : (thrSigF 𝔸 Fml S).R α)
      (px' ps' : Part 𝔸 W Fml), x = Tree.node α κ ∧ Step M sem τ g a B N τ' ∧
        FJThr a t Q (Tree.bind (κ b) k) ct (Tree.bind (κ b) k') pp pp' px' ps' σ' τ' := by
  obtain ⟨z, hFσ, ez, er, -⟩ := h.fits_down hF
  obtain ⟨S₀, hS₀⟩ : ∃ S₀, S₀ = σ.setThr t (Tree.bind x k') px := ⟨_, rfl⟩
  have ht₀ : S₀.pool.val t = some (Tree.bind x k', px) := by
    rw [hS₀]
    exact FMap.val_insert_self _ _ _
  have hσ₀ : ∀ c p, S₀.setThr t c p = σ.setThr t c p := fun c p => by
    rw [hS₀, Cfg.setThr_setThr]
  have hσ₁ : S₀.setThr t (Tree.bind x k) ps = σ := by
    rw [hσ₀, Cfg.setThr_self h.thr_s]
  obtain ⟨gf, hgf, hF₀⟩ := FitsAt.unframe (σ := S₀) (c' := Tree.bind x k)
    (by rw [hσ₁]; exact hFσ) ht₀ h.split
  have hA : FJL a t Q (fun u v w => v = some (ct, pp') ∧ w = u) S₀ τ := by
    rw [hS₀]
    exact ⟨h.fj.setThr_left h.ne _ _, h.thr_t, h.thr_a.trans (FMap.val_insert_self _ _ _).symm⟩
  have hnrb : ∀ v, (Tree.bind x k') ≠ Tree.ret v := Tree.bind_ne_ret_of_ne hnr
  have hnsb : ∀ κ, (Tree.bind x k') ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ :=
    fun κ e => by
      obtain ⟨κ₁, e₁, -⟩ := Tree.bind_eq_node hnr e
      exact hns κ₁ e₁
  -- the step, with `stop` after the body
  obtain ⟨α, κ, b, p₁, hxe, ht₁, hstep₁⟩ := hs.cont (k' := k') h.thr_s hnr hns
    (fun P Q' κ e => ((e ▸ hx : Tree.ChildStops (Tree.node ⟨.inr .fork, (P, Q')⟩ κ)).child).bind_eq
      _ _)
  rw [← hσ₀] at hstep₁
  -- the step, without the other side of the part
  obtain ⟨S₁, c', p', pf', hstep₀, ht₂, hpf', e₁, _⟩ := hstep₁.unframe_of ht₀ h.split hgf hF₀ hsa
    hd hnrb hnsb
  have e₂ := congrArg (fun ρ : Cfg 𝔸 S W Fml X => ρ.pool.val t) e₁
  obtain ⟨hc', hp'⟩ := Prod.mk.inj (Option.some.inj
    ((FMap.val_insert_self _ _ _).symm.trans (e₂.trans (FMap.val_insert_self _ _ _))))
  -- the step of the child
  obtain ⟨τ₁, hstep, hA₁⟩ := Step.carry_ren
    (R := FJL a t Q (fun u v w => v = some (ct, pp') ∧ w = u))
    (g' := g) (s' := a) fjl_carries_up
    (fun c p hR => ⟨(hR.1.setThr_left h.ne c p).setThr_right c p,
      (FMap.val_insert_of_ne _ h.ne.symm _).trans hR.2.1,
      (FMap.val_insert_self _ _ _).trans (FMap.val_insert_self _ _ _).symm⟩)
    hstep₀ hA
    (by
      show τ.toTbl = S₀.toTbl.thIns a (Q, .running)
      rw [h.fj.tbl, hS₀]
      rfl)
    haB (fun c p hc => h.no_hdl hF (h.thr_a.trans (ht₀.symm.trans hc)) h.ne)
    (h.thr_a.trans ht₀.symm)
    (fun v p e => hnrb v (Prod.mk.inj (Option.some.inj (ht₀.symm.trans e))).1)
    (fun κ p e => hnsb κ (Prod.mk.inj (Option.some.inj (ht₀.symm.trans e))).1)
    (fun z₁ hz₁ => by
      obtain rfl := hz₁.func hF₀.prod
      refine ⟨z', hF.prod, ez.symm, fun b hbB hb hb' => ?_⟩
      rw [er, FMap.dom_insert] at hb'
      rcases Finset.mem_insert.1 hb' with e | hb'
      · exact haB (e ▸ hbB)
      · exact hb hb')
    (fun b hb hbp hbo => by
      have hbt : b ≠ t := fun e => hbp (e ▸ FMap.mem_dom_of_eq_some ht₀)
      have hba : b ≠ a := fun e => haB (by rw [hb, e]; exact Finset.mem_singleton_self a)
      refine ⟨fun hm => hbp ?_, ?_, hbt, hba⟩
      · rw [hS₀]
        show b ∈ insert t σ.pool.dom
        exact Finset.mem_insert_of_mem ((h.fj.mem_pool (FMap.mem_dom_of_eq_some h.thr_s)
          (FMap.mem_dom_of_eq_some h.thr_t) hba).1 hm)
      · rw [h.fj.out]
        rw [hS₀] at hbo
        exact hbo)
  have hσ' : σ' = S₁.setThr t (Tree.bind (κ b) k) p₁ := by
    rw [← Cfg.setThr_self ht₁, ← Cfg.setThr_setThr σ' t (Tree.bind (κ b) k') _ p₁,
      e₁, Cfg.setThr_setThr]
  refine ⟨τ₁, α, κ, b, p', p₁, hxe, hstep, ⟨?_, ?_, hA₁.2.1, ?_, ?_, h.hd, h.ne⟩⟩
  · rw [hσ']
    exact hA₁.1.setThr_left h.ne _ _
  · exact ht₁
  · rw [hA₁.2.2, ht₂, hc']
  · rw [hp']
    exact hpf'

end Body

private inductive JFRun (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] (t : 𝔸) (Q : Fml)
    (κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X)
    (Z : Type u) (r : Tree (thrSigF 𝔸 Fml S).R X) :
    ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  /-- in the middle of the body -/
  | mid {D D' : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {q : E.Q} {a : 𝔸}
      {pp pp' px ps : Part 𝔸 W Fml} {x : Tree (thrSigF 𝔸 Fml S).R Z} : D' ⊆ D → a ∈ D →
      FJMid a t Q κs r pp pp' x px ps σ τ → Tree.ChildStops x →
      Valid M sem E (fun _ => Set.univ) (fun _ => ∅) t (D, σ, q) →
      Sound M sem E (D', τ, q) →
      Known E D σ q → Fits sem τ (E.part q) →
      JFRun M sem E t Q κs Z r 0 (D, σ, q) (D', τ, q)
  /-- after the body -/
  | done {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} : w.1 ⊆ u.1 → w.2 = u.2 →
      JFRun M sem E t Q κs Z r 0 u w

variable {t : 𝔸} {P Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Z : Type u} {c : Tree (thrSigF 𝔸 Fml S).R Z} {r : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

private theorem jf_run_isim [MulAction (FinPerm 𝔸) E.Q] (hW : NomSepAlg.W1 𝔸 W) :
    (sys M sem E).ISim (sys M sem E) (JFRun M sem E t Q κs Z r) where
  step n u w u' hR hstep := by
    cases hR with
    | @mid D D' σ τ q a pp pp' px ps x hD haD hM hx hsafe hsa hK hfit =>
      have hK' := Known.step hW (s := (D, σ, q)) hK hstep
      have hv' := hsafe.tr (Or.inl hstep)
      cases hstep with
      | @mk _ _ σ₁ _ s B N z hF hs hd =>
        obtain ⟨z', hFτ⟩ := hfit
        obtain ⟨z₀, hF₀, ez, er, haz⟩ := hM.fits_down hFτ
        obtain rfl : z = z₀ := hF.prod.func hF₀.prod
        have haB : a ∉ B := fun h' =>
          Finset.disjoint_left.1 hd h' (Finset.mem_union_left _ haD)
        have hdB : Disjoint B D := hd.mono_right Finset.subset_union_left
        have hdis : Disjoint B (D' ∪ supp z'.1) := by
          rw [← ez]
          exact hd.mono_right (Finset.union_subset_union_left hD)
        have hsub : D' ∪ N ∪ supp z'.1 ⊆ D ∪ N ∪ supp z.1 := by
          rw [← ez]
          exact Finset.union_subset_union_left (Finset.union_subset_union_left hD)
        have haD' : a ∈ D ∪ N ∪ supp z.1 :=
          Finset.mem_union_left _ (Finset.mem_union_left _ haD)
        by_cases hst : s = t
        · rw [hst] at hs
          rcases Tree.cases x with rfl | ⟨v, rfl⟩ | ⟨α, κ, rfl⟩
          · obtain ⟨-, α, κ, -, -, -, hxe, -⟩ := FJThr.step_body_head hM hx
              (fun v => Tree.bot_ne_ret v) (fun κ => Tree.bot_ne_node _ κ) hFτ hs haB
                (hsa.runHead hM.thr_a) (hdB.mono_right hD)
            exact (Tree.bot_ne_node _ _ hxe).elim
          · have hpx : px ∈ sem Q := RunLaw.child_stop hsa
              (by rw [hM.thr_a, Tree.ret_bind]) hM.fj.tok_a
            obtain ⟨v₁, D'', e1, e2, hD''⟩ := hM.finish (M := M) (E := E) (q := q) hFτ hpx D'
            rw [← ez] at hD''
            have hps : supp (𝔸 := 𝔸) px ⊆ D := by
              have h1 := (Cfg.supports_thr hK.pool hM.thr_s).2.2
              rw [part_W1 hW _ _ _ hM.split] at h1
              exact Finset.subset_union_left.trans h1
            have hD₃ : D'' ⊆ D ∪ supp z.1 := by
              intro b hb
              have h1 := hD'' hb
              simp only [Finset.mem_union] at h1 ⊢
              rcases h1 with (h1 | h1) | h1
              · exact Or.inl (hD h1)
              · exact Or.inr h1
              · exact Or.inl (hps h1)
            have e3 := EStep.mk (D := D'') hF hs
              (hd.mono_right (Finset.union_subset hD₃ Finset.subset_union_right))
            refine Or.inl ⟨0, v₁, _, e1, (Relation.ReflTransGen.single e2).tail e3,
              JFRun.done ?_ rfl⟩
            intro b hb
            simp only [Finset.mem_union] at hb ⊢
            rcases hb with (h1 | h1) | h1
            · rcases Finset.mem_union.1 (hD₃ h1) with h1 | h1
              · exact Or.inl (Or.inl h1)
              · exact Or.inr h1
            · exact Or.inl (Or.inr h1)
            · exact Or.inr h1
          · have hnr : ∀ v, Tree.node α κ ≠ Tree.ret v := fun v e =>
              Tree.ret_ne_node _ _ _ e.symm
            by_cases hns : ∀ κ', Tree.node α κ ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ'
            · obtain ⟨τ', α', κ', b, px', ps', hxe, hstepτ, hM'⟩ :=
                FJThr.step_body_head hM hx hnr hns hFτ hs haB
                (hsa.runHead hM.thr_a) (hdB.mono_right hD)
              have hx' : Tree.ChildStops (κ' b) := (hxe ▸ hx).sub b
              exact Or.inl ⟨0, _, _, EStep.mk hFτ hstepτ hdis, Relation.ReflTransGen.refl,
                JFRun.mid hsub haD' hM' hx' hv' (hsa.step (EStep.mk hFτ hstepτ hdis))
                  hK' (hstepτ.fits ⟨z', hFτ⟩)⟩
            · obtain ⟨κ', e⟩ := not_forall_not.1 hns
              exact (hsafe.here.2.stop _ _ (by rw [hM.thr_s, e, Tree.bind_node])).elim
        · obtain ⟨τ', hstepτ, hM'⟩ := hM.step_other_up hFτ hs hst haB
          exact Or.inl ⟨0, _, _, EStep.mk hFτ hstepτ hdis, Relation.ReflTransGen.refl,
            JFRun.mid hsub haD' hM' hx
              hv' (hsa.step (EStep.mk hFτ hstepτ hdis))
              hK' (hstepτ.fits ⟨z', hFτ⟩)⟩
    | @done u w h1 h2 =>
      obtain ⟨w', hw', hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).step u w u' ⟨h1, h2⟩
        hstep
      exact Or.inl ⟨0, w', w', hw', Relation.ReflTransGen.refl, JFRun.done hR'.1 hR'.2⟩
  move n u w acc u' hR hmove := by
    cases hR with
    | @mid D D' σ τ q a pp pp' px ps x hD haD hM hx hsafe hsa hK hfit =>
      have hK' := Known.move (s := (D, σ, q)) hK hmove
      have hv' := hsafe.tr (Or.inr ⟨_, hmove⟩)
      cases hmove with
      | @mk _ _ σ₁ _ q' B N l z hF hmE hmv hfit' hd =>
        obtain ⟨z', hFτ⟩ := hfit
        obtain ⟨z₀, hF₀, ez, er, haz⟩ := hM.fits_down hFτ
        obtain rfl : z = z₀ := hF.prod.func hF₀.prod
        have hmade : a ∉ l.made := fun h' => Finset.disjoint_left.1 hd
          (hK.env.fresh _ _ _ _ _ _ hmE h') (Finset.mem_union_left _ haD)
        obtain ⟨τ₁, hmvτ, hM'⟩ := hM.move_up hFτ hmv hmade
        obtain ⟨z₂, hF₂⟩ := hfit'
        obtain ⟨z₂', hF₂', -⟩ := hM'.fits_up hF₂ (hmv.no_run hF hF₂.prod haz hmade)
        have mv : (sys M sem E).move (D', τ, q) acc _ := EMove.mk hFτ hmE hmvτ ⟨z₂', hF₂'⟩ (by
          rw [← ez]
          exact hd.mono_right (Finset.union_subset_union_left hD))
        refine ⟨0, acc, _, mv, id, JFRun.mid ?_
          (Finset.mem_union_left _ (Finset.mem_union_left _ haD)) hM' hx
          hv' (hsa.move mv) hK' ⟨z₂', hF₂'⟩⟩
        rw [← ez]
        exact Finset.union_subset_union_left (Finset.union_subset_union_left hD)
    | @done u w h1 h2 =>
      obtain ⟨b', w', hw', hb, hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).move u w acc u'
        ⟨h1, h2⟩ hmove
      exact ⟨0, b', w', hw', hb, JFRun.done hR'.1 hR'.2⟩
  bot n u w hR hb := by
    cases hR with
    | @mid D D' σ τ q a pp pp' px ps x hD haD hM hx hsafe hsa hK hfit =>
      obtain ⟨s, p₁, hs⟩ := hb
      by_cases hst : s = t
      · rw [hst] at hs
        have e := (Prod.mk.inj (Option.some.inj (hM.thr_s.symm.trans hs))).1
        rcases Tree.cases x with rfl | ⟨v, rfl⟩ | ⟨α, κ, rfl⟩
        · exact ⟨_, Relation.ReflTransGen.refl, a, px, by rw [hM.thr_a, Tree.bot_bind]⟩
        · have hpx : px ∈ sem Q := RunLaw.child_stop hsa
              (by rw [hM.thr_a, Tree.ret_bind]) hM.fj.tok_a
          obtain ⟨z', hFτ⟩ := hfit
          obtain ⟨v₁, D'', e1, e2, -⟩ := hM.finish (M := M) (E := E) (q := q) hFτ hpx D'
          exact ⟨_, (Relation.ReflTransGen.single e1).tail e2, t, p₁, hs⟩
        · rw [Tree.bind_node] at e
          exact (Tree.bot_ne_node _ _ e.symm).elim
      · have hsa' : s ≠ a := fun e => by
          rw [e, hM.fj.no_a] at hs
          cases hs
        exact ⟨_, Relation.ReflTransGen.refl, s, p₁, (hM.fj.thr s hst hsa').trans hs⟩
    | @done u w h1 h2 =>
      refine ⟨w, Relation.ReflTransGen.refl, ?_⟩
      show w.2.1.AtBot
      rw [h2]
      exact hb

private theorem JFRun.same [MulAction (FinPerm 𝔸) E.Q] {n : ℕ}
    {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : JFRun M sem E t Q κs Z r n u w) :
    w.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → w.2.1 = u.2.1) := by
  cases h with
  | mid hD haD hM hx hsafe hsa hK hfit =>
    exact ⟨rfl, fun he => absurd (FMap.mem_dom_of_eq_some hM.thr_s) (by rw [he]; simp)⟩
  | done h1 h2 => exact ⟨by rw [h2], fun _ => by rw [h2]⟩

private theorem JFRun.dead [MulAction (FinPerm 𝔸) E.Q] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : JFRun M sem E t Q κs Z r n u w) (hG : Sound M sem E u)
    (hK' : Known E w.1 w.2.1 w.2.2) (hne : u.2.1.pool.dom ≠ ∅) (hd : (sys M sem E).Dead u) :
    ∃ w', (sys M sem E).SReach w w' ∧ w'.2.1.pool.dom ≠ ∅ ∧ (sys M sem E).Dead w' := by
  cases h with
  | @mid D D' σ τ q a pp pp' px ps x hD haD hM hx hsafe hsa hK hfit =>
    obtain ⟨z, hFσ, hwt⟩ := waits_of_dead_sound hG hd hM.thr_s
    obtain ⟨z', hF'⟩ := hfit
    obtain ⟨z₀, hF₀, ez, -, -⟩ := hM.fits_down hF'
    obtain rfl : z = z₀ := hFσ.prod.func hF₀.prod
    rcases Tree.cases x with rfl | ⟨v, rfl⟩ | ⟨α, κ, rfl⟩
    · rw [Tree.bot_bind] at hwt
      obtain ⟨α, κ, e⟩ := hwt.node
      exact (Tree.bot_ne_node _ _ e).elim
    · -- the body has returned: the child stops and the parent joins it
      have hpx : px ∈ sem Q := RunLaw.child_stop hsa
              (by rw [hM.thr_a, Tree.ret_bind]) hM.fj.tok_a
      obtain ⟨v₁, D'', h1, h2, -⟩ := hM.finish (M := M) (E := E) (q := q) hF' hpx D'
      have hr : (sys M sem E).SReach (D', τ, q) (D'', σ, q) :=
        Relation.ReflTransGen.head h1 (Relation.ReflTransGen.single h2)
      exact ⟨_, hr, hne, dead_names hW hE hsem (Known.reach hW hr.reach hK') hd⟩
    · rw [Tree.bind_node] at hwt
      have hta : τ.pool.val a =
          some (Tree.node α fun b => (κ b).bind fun _ => stopN κs, px) := by
        rw [hM.thr_a, Tree.bind_node]
      have hdead : (sys M sem E).Dead (D, τ, q) := by
        refine ⟨?_, ?_⟩
        · rintro ⟨s, p₁, hs⟩
          by_cases hsa' : s = a
          · rw [hsa'] at hs
            exact Tree.bot_ne_node _ _ (Prod.mk.inj (Option.some.inj (hs.symm.trans hta))).1
          · by_cases hst : s = t
            · rw [hst] at hs
              exact Tree.bot_ne_node _ _
                (Prod.mk.inj (Option.some.inj (hs.symm.trans hM.thr_t))).1
            · exact hd.1 ⟨s, p₁, (hM.fj.thr s hst hsa').symm.trans hs⟩
        · rintro u' (hs | ⟨acc, hm⟩)
          · cases hs with
            | @mk _ _ τ₁ _ s B N z₁ hF₁ hs hdis =>
              obtain rfl : z₁ = z' := hF₁.prod.func hF'.prod
              have hdB : Disjoint B D := hdis.mono_right Finset.subset_union_left
              by_cases hsa' : s = a
              · rw [hsa'] at hs
                exact Step.not_of_waits hwt hF' ez.symm hM.fj.th_up
                  (fun ℓ R e => by rw [hM.fj.lk_eq]; exact e) hta hs hdB
              · by_cases hst : s = t
                · rw [hst] at hs
                  exact Step.not_join hs hM.thr_t (not_stopped_of_running hM.fj.th_a)
                · obtain ⟨⟨cs', ps'⟩, hcs⟩ :=
                    Option.ne_none_iff_exists'.1 ((τ.pool.hdom s).1 hs.mem_pool)
                  have hσs : σ.pool.val s = some (cs', ps') :=
                    (hM.fj.thr s hst hsa').symm.trans hcs
                  obtain ⟨z'', hF'', hws⟩ := waits_of_dead_sound hG hd hσs
                  obtain rfl : z = z'' := hFσ.prod.func hF''.prod
                  obtain ⟨α', κ', rfl⟩ := hws.node
                  exact Step.not_of_waits hws hF' ez.symm hM.fj.th_up
                    (fun ℓ R e => by rw [hM.fj.lk_eq]; exact e) hcs hs hdB
          · cases hm with
            | @mk _ _ τ₁ _ q' B N l z₁ hF₁ hmE hmv hfit' hdis =>
              obtain rfl : z₁ = z' := hF₁.prod.func hF'.prod
              obtain ⟨σ₁, hmvσ, hM'⟩ := hM.move_down hF' hmv
              obtain ⟨z₂', hF₂'⟩ := hfit'
              obtain ⟨z₂, hF₂, -⟩ := hM'.fits_down hF₂'
              exact hd.2 _ (Or.inr ⟨acc, EMove.mk hFσ hmE hmvσ ⟨z₂, hF₂⟩ (by
                rw [ez]
                exact hdis)⟩)
      exact ⟨_, Relation.ReflTransGen.refl,
        fun e => absurd (FMap.mem_dom_of_eq_some hM.thr_t) (by rw [e]; simp),
        dead_names hW hE hsem hK' hdead⟩
  | done h1 h2 =>
    obtain ⟨D, σ, q⟩ := u
    obtain ⟨D', σ', q'⟩ := w
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (σ', q') = (σ, q) from h2)
    exact ⟨_, Relation.ReflTransGen.refl, hne, dead_names hW hE hsem hK' hd⟩

theorem RunLaw.join_fork (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hc : Tree.ChildStops c)
    (hs : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p)
    (hs' : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c fun _ => r) p) :
    LeR M sem (fun _ => ∅) D (Tree.bind c fun _ => r)
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p := by
  refine RunLaw.of_valid_pools hW hs' hs fun E _ D₁ q t T o _ _ hK hK' hv hv' => ?_
  obtain ⟨z, hFz⟩ := hv'.sound.here.fits
  obtain ⟨hP, pc, pp, hpc, hsplit⟩ :=
    not_thrFault_fork (hv'.sound.thread (FMap.val_single_self _ _)).1
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset
    (D₁ ∪ supp z.1 ∪ T.th.dom ∪ z.2.1.dom ∪ z.2.2.2.dom ∪ {t})
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at ha
  obtain ⟨⟨⟨⟨⟨haD, haz1⟩, haT⟩, hah⟩, har⟩, hat⟩ := ha
  have hTa : T.th.val a = none := FMap.not_mem_dom_iff.1 haT
  have ht₀ : (Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p o :
      Cfg 𝔸 S W Fml X).pool.val t =
        some (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r), p) :=
    FMap.val_single_self _ _
  obtain ⟨e₀, -, hpe⟩ :=
    hFz.prod.take (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht₀))
  rw [Cfg.part_thr_of ht₀] at hpe
  have hpa : a ∉ pp.2.1.dom := FMap.not_mem_dom_iff.2
    (hdl_none_of_sub (Sub.trans ⟨pc, hsplit⟩ (Sub.of_join_left hpe))
      (FMap.not_mem_dom_iff.1 hah))
  have hpp' := join_hdl_of_not_mem Q hpa
  have step1 := Step.fork (M := M) (sem := sem) (g := E.part q) ht₀ hP hpc hsplit
    (show a ∉ (FMap.single t _).dom from FMap.not_mem_dom_iff.2 (by simp [hat]))
    (show a ∉ (FMap.empty : FMap 𝔸 (X × Part 𝔸 W Fml)).dom by simp)
    (TAct.fork a Q hTa hpp') hFz.prod har
  have e1 := EStep.mk (D := D₁) hFz step1
    (Finset.disjoint_singleton_left.2 fun h => (Finset.mem_union.1 h).elim haD haz1)
  have hD₂ : D₁ ⊆ D₁ ∪ {a} ∪ supp z.1 :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have haD₂ : a ∈ D₁ ∪ {a} ∪ supp z.1 :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self a))
  have hv₂ := RunLaw.valid_more hv hD₂
  have hsa := hv'.sound.step e1
  have mid := PoolLeR.of_isim hW (jf_run_isim hW) (fun _ _ _ h => h.same)
    (fun _ _ _ h hGu _ _ hKv hne hd => h.dead hW hE hsem hGu hKv hne hd)
    (JFRun.mid (Finset.Subset.refl _) haD₂
      (FJMid.start hat hTa (tokOne_val_of_ne hat o) rfl hsplit hpp') hc
      hv₂ hsa (hK.mono hD₂) (step1.fits ⟨z, hFz⟩))
    (hK.mono hD₂) (Known.step hW hK' e1) hv₂.sound hsa
  exact ⟨PoolLe.of_sreach_le hW hE hsem hK hK' hD₂ (Relation.ReflTransGen.single e1) mid.le,
    stuck_of_sreach_le hW hE hsem hK hK' hD₂ (Relation.ReflTransGen.single e1) mid.stuck⟩

end SSA.Pool
