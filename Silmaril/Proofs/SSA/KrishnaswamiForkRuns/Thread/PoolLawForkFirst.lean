module

public import Silmaril.SSA.KrishnaswamiForkRuns.Thread.PoolLawForkFirst.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawForkFirst.lean
   Revision e04d168ec2635047a28e811ac3a9ae083c458cab.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-fork-scheduling.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

namespace Ve04d168e.SC.Pool.Proofs

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml X}

section Body

variable {a t : 𝔸} {Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Zd : Type u} {r : Zd → Tree (thrSigF 𝔸 Fml S).R X} {x : Tree (thrSigF 𝔸 Fml S).R Zd}
  {pp pp' pq ps : Part 𝔸 W Fml} {σ τ : Cfg 𝔸 S W Fml X} {g z' : Part 𝔸 W Fml}
  {ca : Tree (thrSigF 𝔸 Fml S).R X} {k k' : Zd → Tree (thrSigF 𝔸 Fml S).R X}

theorem FJThr.not_join {ct : Tree (thrSigF 𝔸 Fml S).R X}
    (h : FJThr a t Q (x.bind k) ct ca pp pp' pq ps σ τ) (hF : FitsAt sem τ g z')
    {Rel : SafeRelD 𝔸 S W Fml X}
    {Qr : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D₀ : Finset 𝔸} (hsafe : M.SafeDFRev sem Rel Qr Sp D₀ (x.bind k) ps) {b : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, b⟩ → Tree (thrSigF 𝔸 Fml S).R Zd}
    (hx : x = Tree.node ⟨.inr .join, b⟩ κ) : b ≠ a := by
  rintro rfl
  obtain ⟨Qf, p₀, hj, -⟩ := hsafe.join b _ (by rw [hx, Tree.bind_node])
  have h1 : ps.2.1.val b = some ⟨Qf⟩ := hdl_sub ⟨p₀, hj⟩
  rw [h.no_hdl_s hF] at h1
  cases h1

theorem FJThr.not_detach {ct : Tree (thrSigF 𝔸 Fml S).R X}
    (h : FJThr a t Q (x.bind k) ct ca pp pp' pq ps σ τ) (hF : FitsAt sem τ g z')
    {Rel : SafeRelD 𝔸 S W Fml X}
    {Qr : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D₀ : Finset 𝔸} (hsafe : M.SafeDFRev sem Rel Qr Sp D₀ (x.bind k) ps) {b : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, b⟩ → Tree (thrSigF 𝔸 Fml S).R Zd}
    (hx : x = Tree.node ⟨.inr .detach, b⟩ κ) : b ≠ a := by
  rintro rfl
  obtain ⟨Qf, p₀, hj, -⟩ := hsafe.detach b _ (by rw [hx, Tree.bind_node])
  have h1 : ps.2.1.val b = some ⟨Qf⟩ := hdl_sub ⟨p₀, hj⟩
  rw [h.no_hdl_s hF] at h1
  cases h1

variable {B N : Finset 𝔸} {τ' : Cfg 𝔸 S W Fml X}

theorem FJThr.step_down_body
    (h : FJThr a t Q (x.bind r) (x.bind fun v => joinN a (r v)) ca pp pp' pq ps σ τ)
    (hx : Tree.ChildStops x) {D' : Finset 𝔸} {Rel : SafeRelD 𝔸 S W Fml X}
    (hsafe : M.SafeDFRev sem Rel (fun _ => Set.univ) (fun _ => ∅) D' (x.bind r) ps)
    (hF : FitsAt sem τ g z') {s : 𝔸} (hs : Step M sem τ g s B N τ') (hsa : s ≠ a) (haB : a ∉ B)
    (hd : Disjoint B D') (hret : ∀ v, x = Tree.ret v → s ≠ t) :
    ∃ (σ' : Cfg 𝔸 S W Fml X) (z : Part 𝔸 W Fml) (x' : Tree (thrSigF 𝔸 Fml S).R Zd)
      (pp₁ pp₁' ps₁ : Part 𝔸 W Fml), FitsAt sem σ g z ∧ z.1 = z'.1 ∧ Step M sem σ g s B N σ' ∧
        FJThr a t Q (x'.bind r) (x'.bind fun v => joinN a (r v)) ca pp₁ pp₁' pq ps₁ σ' τ' ∧
        Tree.ChildStops x' := by
  by_cases hst : s = t
  · rw [hst] at hs
    have step : ∀ (hnr : ∀ v, x ≠ Tree.ret v)
        (hns : ∀ κ, x ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ),
        ∃ (σ' : Cfg 𝔸 S W Fml X) (z : Part 𝔸 W Fml) (x' : Tree (thrSigF 𝔸 Fml S).R Zd)
          (pp₁ pp₁' ps₁ : Part 𝔸 W Fml), FitsAt sem σ g z ∧ z.1 = z'.1 ∧
            Step M sem σ g s B N σ' ∧
            FJThr a t Q (x'.bind r) (x'.bind fun v => joinN a (r v)) ca pp₁ pp₁' pq ps₁ σ' τ' ∧
            Tree.ChildStops x' := by
      intro hnr hns
      obtain ⟨σ', α, κ, b, pp₁, pp₁', ps₁, z, hxe, hFσ, ez, hstepσ, hM', -⟩ :=
        FJThr.step_par_down_of h hx hnr hns hF hs haB hsafe hd
      rw [hst]
      exact ⟨σ', z, κ b, pp₁, pp₁', ps₁, hFσ, ez, hstepσ, hM', (hxe ▸ hx).sub b⟩
    rcases Tree.cases x with rfl | ⟨v, rfl⟩ | ⟨α, κ, rfl⟩
    · exact step (fun v => Tree.bot_ne_ret v) (fun κ => Tree.bot_ne_node _ κ)
    · exact (hret v rfl hst).elim
    · have hnr : ∀ v, Tree.node α κ ≠ Tree.ret v := fun v e => Tree.ret_ne_node _ _ _ e.symm
      by_cases hns : ∀ κ', Tree.node α κ ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ'
      · exact step hnr hns
      · obtain ⟨κ', e⟩ := not_forall_not.1 hns
        have h1 := hsafe.stop _ (by rw [e, Tree.bind_node])
        exact absurd h1 (Set.notMem_empty _)
  · obtain ⟨σ', z, hFσ, ez, hstepσ, hM'⟩ := h.step_other_down hF hs hst hsa haB
    exact ⟨σ', z, x, pp, pp', ps, hFσ, ez, hstepσ, hM', hx⟩

end Body

section ChildRun

variable {a t : 𝔸} {Q : Fml} {pp pp' : Part 𝔸 W Fml} {ct : Tree (thrSigF 𝔸 Fml S).R X}
  {Zc : Type u} {k k' : Zc → Tree (thrSigF 𝔸 Fml S).R X}

theorem FJThr.trun_down_sound {x : Tree (thrSigF 𝔸 Fml S).R Zc}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {y : Zc} (h : TRun M sem E a k' x u y u') :
    ∀ {σ : Cfg 𝔸 S W Fml X} {D' : Finset 𝔸} {px ps : Part 𝔸 W Fml},
      FJThr a t Q (x.bind k) ct (x.bind k') pp pp' px ps σ u.2.1 → D' ⊆ u.1 →
      Sound M sem E (D', σ, u.2.2) →
      ∃ (D₁' : Finset 𝔸) (σ₁ : Cfg 𝔸 S W Fml X) (px₁ ps₁ : Part 𝔸 W Fml), D₁' ⊆ u'.1 ∧
        TRun M sem E t k x (D', σ, u.2.2) y (D₁', σ₁, u.2.2) ∧ u'.2.2 = u.2.2 ∧
        FJThr a t Q (k y) ct (k' y) pp pp' px₁ ps₁ σ₁ u'.2.1 := by
  induction h with
  | ret y u =>
    intro σ D' px ps hM hD _
    rw [Tree.ret_bind, Tree.ret_bind] at hM
    exact ⟨D', σ, px, ps, hD, TRun.ret y _, rfl, hM⟩
  | @step D τ q z' k₀ v₀ κ p e B b w' h' y u' hF ht he hpe hact hj' hd hrest ih =>
    intro σ D' px ps hM hD hG
    have hM' : FJThr a t Q ((Tree.node ⟨.inl k₀, v₀⟩ κ).bind k) ct
        ((Tree.node ⟨.inl k₀, v₀⟩ κ).bind k') pp pp' px ps σ τ := hM
    have hD' : D' ⊆ D := hD
    have hG' : Sound M sem E (D', σ, q) := hG
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans hM'.thr_a))
    obtain ⟨z, hFσ, ez, -, -⟩ := hM'.fits_down hF
    obtain ⟨eσ, heσ, hpeσ⟩ := Cfg.take_thr hFσ.prod hM'.thr_s
    have h1 : Join p.1 e.1 z.1 := by rw [ez]; exact hpe.1
    obtain ⟨f, hf, hpf⟩ := join_assoc hM'.split.1 hpeσ.1
    obtain rfl : f = e.1 := join_cancel (join_comm hpf) (join_comm h1)
    obtain ⟨ht', hht', hj₂⟩ := join_assoc' hj' hf
    have hact' : M.ActStep ⟨k₀, v₀⟩ z.1 B b w' := by rw [ez]; exact hact
    have hdσ : Disjoint B (D' ∪ supp z.1) := by
      rw [ez]
      exact hd.mono_right (Finset.union_subset_union_left hD')
    obtain ⟨h₂, hh₂, -⟩ := ((hG'.safeDF hM'.thr_s).base k₀ v₀ (fun b => (κ b).bind k)
      (Tree.bind_node _ _ _) eσ.1 z.1 hpeσ.1).2 B b w' hact'
      (hdσ.mono_right Finset.subset_union_left)
    obtain rfl : h₂ = ht' := join_cancel hh₂ hj₂
    have hM₂ : FJThr a t Q ((κ b).bind k) ct ((κ b).bind k') pp pp' (h', p.2) (h₂, ps.2)
        (σ.setThr t ((κ b).bind k) (h₂, ps.2)) (τ.setThr a ((κ b).bind k') (h', p.2)) :=
      ⟨(hM'.fj.setThr_left hM'.ne _ _).setThr_right _ _, FMap.val_insert_self _ _ _,
        (FMap.val_insert_of_ne _ hM'.ne.symm _).trans hM'.thr_t, FMap.val_insert_self _ _ _,
        ⟨hht', hM'.split.2⟩, hM'.hd, hM'.ne⟩
    have hts : σ.pool.val t = some (Tree.node ⟨.inl k₀, v₀⟩ (fun b => (κ b).bind k), ps) := by
      rw [← Tree.bind_node]
      exact hM'.thr_s
    have e1 := EStep.mk (D := D') hFσ (Step.base (M := M) (sem := sem) hts heσ hpeσ hact' hj₂)
      hdσ
    obtain ⟨D₁', σ₁, px₁, ps₁, hD₁, hrun, eq, hM₁⟩ := ih hM₂
      (show D' ∪ (supp z.1 ∪ supp (b, w')) ∪ supp z.1 ⊆
          D ∪ (supp z'.1 ∪ supp (b, w')) ∪ supp z'.1 by
        rw [ez]
        exact names_step_sub hD')
      (hG'.step e1)
    exact ⟨D₁', σ₁, px₁, ps₁, hD₁, TRun.step hFσ hM'.thr_s heσ hpeσ hact' hj₂ hdσ hrun, eq, hM₁⟩

theorem FJThr.trun_up_sound {x : Tree (thrSigF 𝔸 Fml S).R Zc}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {y : Zc} (h : TRun M sem E t k x u y u') :
    ∀ {τ : Cfg 𝔸 S W Fml X} {Dτ : Finset 𝔸} {px ps : Part 𝔸 W Fml}, a ∉ u'.1 →
      FJThr a t Q (x.bind k) ct (x.bind k') pp pp' px ps u.2.1 τ → u.1 ⊆ Dτ →
      Dτ ⊆ insert a u.1 → Fits sem τ (E.part u.2.2) → Sound M sem E (Dτ, τ, u.2.2) →
      ∃ (Dτ₁ : Finset 𝔸) (τ₁ : Cfg 𝔸 S W Fml X) (px₁ ps₁ : Part 𝔸 W Fml), u'.1 ⊆ Dτ₁ ∧
        Dτ₁ ⊆ insert a u'.1 ∧ u'.2.2 = u.2.2 ∧
        (sys M sem E).Reach (Dτ, τ, u.2.2) (Dτ₁, τ₁, u.2.2) ∧
        FJThr a t Q (k y) ct (k' y) pp pp' px₁ ps₁ u'.2.1 τ₁ ∧ Fits sem τ₁ (E.part u.2.2) := by
  induction h with
  | ret y u =>
    intro τ Dτ px ps _ hM hD hDτ hfit _
    rw [Tree.ret_bind, Tree.ret_bind] at hM
    exact ⟨Dτ, τ, px, ps, hD, hDτ, rfl, Sys.Reach.refl _, hM, hfit⟩
  | @step D σ q z k₀ v₀ κ p e B b w' h' y u' hF ht he hpe hact hj' hd hrest ih =>
    intro τ Dτ px ps haf hM hD hDτ hfit hG
    have hM' : FJThr a t Q ((Tree.node ⟨.inl k₀, v₀⟩ κ).bind k) ct
        ((Tree.node ⟨.inl k₀, v₀⟩ κ).bind k') pp pp' px ps σ τ := hM
    have hD' : D ⊆ Dτ := hD
    have hDτ' : Dτ ⊆ insert a D := hDτ
    have hG' : Sound M sem E (Dτ, τ, q) := hG
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans hM'.thr_s))
    obtain ⟨z', hFτ⟩ : Fits sem τ (E.part q) := hfit
    obtain ⟨z₀, hF₀, ez, -, -⟩ := hM'.fits_down hFτ
    obtain rfl : z₀ = z := hF₀.prod.func hF.prod
    obtain ⟨eτ, heτ, hpeτ⟩ := Cfg.take_thr hFτ.prod hM'.thr_a
    have h1 : Join px.1 eτ.1 z₀.1 := by rw [ez]; exact hpeτ.1
    obtain ⟨f, hf, hpf⟩ := join_assoc hM'.split.1 hpe.1
    obtain rfl : f = eτ.1 := join_cancel (join_comm hpf) (join_comm h1)

    have hBn : B ⊆ u'.1 := by
      obtain ⟨O, -, -, hBs, -⟩ := hact
      refine (hBs.trans ?_).trans (hrest.names)
      exact Finset.subset_union_right.trans
        (Finset.subset_union_right.trans Finset.subset_union_left)
    have haB : a ∉ B := fun hb => haf (hBn hb)
    have hdτ : Disjoint B (Dτ ∪ supp z'.1) := by
      rw [← ez]
      refine Finset.disjoint_left.2 fun x hx hx' => ?_
      rcases Finset.mem_union.1 hx' with h2 | h2
      · rcases Finset.mem_insert.1 (hDτ' h2) with rfl | h3
        · exact haB hx
        · exact Finset.disjoint_left.1 hd hx (Finset.mem_union_left _ h3)
      · exact Finset.disjoint_left.1 hd hx (Finset.mem_union_right _ h2)
    have hact' : M.ActStep ⟨k₀, v₀⟩ z'.1 B b w' := by rw [← ez]; exact hact
    obtain ⟨h₂, hh₂, -⟩ := ((hG'.safeDF hM'.thr_a).base k₀ v₀ (fun b => (κ b).bind k')
      (Tree.bind_node _ _ _) eτ.1 z'.1 hpeτ.1).2 B b w' hact'
      (hdτ.mono_right Finset.subset_union_left)
    obtain ⟨ab, hab, hab'⟩ := join_assoc' hh₂ hf
    obtain rfl : ab = h' := join_cancel hab' hj'
    have hta : τ.pool.val a = some (Tree.node ⟨.inl k₀, v₀⟩ (fun b => (κ b).bind k'), px) := by
      rw [← Tree.bind_node]
      exact hM'.thr_a
    have step1 := Step.base (M := M) (sem := sem) hta heτ hpeτ hact' hh₂
    have e1 := EStep.mk (D := Dτ) hFτ step1 hdτ
    have hM₂ : FJThr a t Q ((κ b).bind k) ct ((κ b).bind k') pp pp' (h₂, px.2) (ab, p.2)
        (σ.setThr t ((κ b).bind k) (ab, p.2)) (τ.setThr a ((κ b).bind k') (h₂, px.2)) :=
      ⟨(hM'.fj.setThr_left hM'.ne _ _).setThr_right _ _, FMap.val_insert_self _ _ _,
        (FMap.val_insert_of_ne _ hM'.ne.symm _).trans hM'.thr_t, FMap.val_insert_self _ _ _,
        ⟨hab, hM'.split.2⟩, hM'.hd, hM'.ne⟩
    obtain ⟨Dτ₁, τ₁, px₁, ps₁, h3, h4, eq, hreach, hM₁, hfit₁⟩ := ih haf hM₂
      (show D ∪ (supp z₀.1 ∪ supp (b, w')) ∪ supp z₀.1 ⊆
          Dτ ∪ (supp z'.1 ∪ supp (b, w')) ∪ supp z'.1 by
        rw [← ez]
        exact names_step_sub hD')
      (show Dτ ∪ (supp z'.1 ∪ supp (b, w')) ∪ supp z'.1 ⊆
          insert a (D ∪ (supp z₀.1 ∪ supp (b, w')) ∪ supp z₀.1) by
        rw [← ez, ← Finset.insert_union, ← Finset.insert_union]
        exact names_step_sub hDτ')
      (step1.fits ⟨z', hFτ⟩) (hG'.step e1)
    exact ⟨Dτ₁, τ₁, px₁, ps₁, h3, h4, eq, (Sys.Reach.step e1).trans hreach, hM₁, hfit₁⟩

end ChildRun

section Sim

variable {t : 𝔸} {Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Zd : Type u} {r : Zd → Tree (thrSigF 𝔸 Fml S).R X}

theorem fs_isim (hfr : ∀ q B N l acc q', E.move q B N l acc q' → l.made ⊆ B) :
    (sys M sem E).ISim (sys M sem E) (FSRel M sem E t Q κs r) where
  step n u w u' hR hstep := by
    cases hR with
    | @run D D' σ τ q a pp pp' pq ps x hD haD hM hx hsafe =>
      cases hstep with
      | @mk _ _ τ₁ _ s B N z' hF hs hd =>
        have haB : a ∉ B := fun h' =>
          Finset.disjoint_left.1 hd h' (Finset.mem_union_left _ haD)
        have hdB : Disjoint B D' := hd.mono_right (hD.trans Finset.subset_union_left)
        have haD' : a ∈ D ∪ N ∪ supp z'.1 :=
          Finset.mem_union_left _ (Finset.mem_union_left _ haD)
        by_cases hsa : s = a
        · rw [hsa] at hs
          obtain ⟨rfl, rfl, -, rfl⟩ := hs.stop_inv hM.thr_a hM.fj.th_a hM.fj.tok_a
          exact Or.inr ⟨1, by decide, FSRel.stopped
            (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left)) haD' hM hx
            hsafe⟩
        · obtain ⟨σ', z, x', pp₁, pp₁', ps₁, hFσ, ez, hstepσ, hM', hx'⟩ :=
            FJThr.step_down_body hM hx (hsafe.safeDF hM.thr_s) hF hs hsa haB hdB (fun v hv hst => by
              rw [hst] at hs
              have ht : τ.pool.val t = some (joinN a (r v), pp') := by
                rw [hM.thr_t, hv, Tree.ret_bind]
              obtain ⟨pq₁, p', T', -, -, hact, -⟩ := hs.join_inv ht
              obtain ⟨Q', p₀, -, ha₁, -, -⟩ := hact.join_inv
              rw [hM.fj.th_a] at ha₁
              cases (Prod.mk.inj (Option.some.inj ha₁)).2)
          have e1 := EStep.mk (M := M) (D := D') hFσ hstepσ (by
            rw [ez]
            exact hd.mono_right (Finset.union_subset_union_left hD))
          refine Or.inl ⟨2, _, _, e1, Relation.ReflTransGen.refl,
            FSRel.run ?_ haD' hM' hx' (hsafe.tr (Or.inl e1))⟩
          rw [ez]
          exact names_step_sub hD
    | @stopped D D' σ τ q a pp pp' pq ps x hD haD hM hx hsafe =>
      cases hstep with
      | @mk _ _ ρ₁ _ s B N z hF hs hd =>
        obtain ⟨z₁, z', -, -, hFτ, e', r'⟩ := hM.fits_stopped hF
        have haB : a ∉ B := fun h' =>
          Finset.disjoint_left.1 hd h' (Finset.mem_union_left _ haD)
        have hdB : Disjoint B D' := hd.mono_right (hD.trans Finset.subset_union_left)
        have haD' : a ∈ D ∪ N ∪ supp z.1 :=
          Finset.mem_union_left _ (Finset.mem_union_left _ haD)
        have hsa : s ≠ a := fun e => by
          have h1 := hs.mem_pool
          rw [e, FMap.mem_dom_iff,
            show (τ.stopThr a Q pq).pool.val a = none from FMap.val_erase_self _ _] at h1
          obtain ⟨_, h2⟩ := h1
          cases h2
        by_cases hj : s = t ∧ ∃ v, x = Tree.ret v
        · obtain ⟨rfl, v, rfl⟩ := hj
          have ht : (τ.stopThr a Q pq).pool.val s = some (joinN a (r v), pp') := by
            have h1 := (FMap.val_erase_of_ne _ hM.ne.symm).trans hM.thr_t
            rwa [Tree.ret_bind] at h1
          have e := Step.joinN_eq hM.hd (join_comm hM.split) hs ht (FMap.val_insert_self _ _ _)
          have e2 := hM.stopThr_ahead
          rw [Tree.ret_bind] at e2
          refine Or.inr ⟨0, by decide, FSRel.done
            (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left)) ?_⟩
          show (σ, q) = (ρ₁, q)
          rw [e, e2]
        · have hret : ∀ v, x = Tree.ret v → s ≠ t := fun v hv hst => hj ⟨hst, v, hv⟩
          have hthr : ∀ {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml},
              (τ.stopThr a Q pq).pool.val s = some (c, p) → τ.pool.val s = some (c, p) :=
            fun hp => (FMap.val_erase_of_ne _ hsa).symm.trans hp
          have hnj : ∀ (b : 𝔸) κ (p p₀ : Part 𝔸 W Fml) (Q' : Fml),
              (τ.stopThr a Q pq).pool.val s = some (Tree.node ⟨.inr .join, b⟩ κ, p) →
              Join p₀ (hdl W b Q') p → b ≠ a := by
            intro b κ p p₀ Q' hp hjn
            have hp' := hthr hp
            by_cases hst : s = t
            · rw [hst, hM.thr_t] at hp'
              obtain ⟨e, -⟩ := Prod.mk.inj (Option.some.inj hp')
              obtain ⟨κ₁, e₁, -⟩ := Tree.bind_eq_node (fun v hv => hret v hv hst) e
              exact FJThr.not_join hM hFτ (hsafe.safeDF hM.thr_s) e₁
            · rintro rfl
              have h1 : p.2.1.val b = some ⟨Q'⟩ := hdl_sub ⟨p₀, hjn⟩
              rw [hM.no_hdl hFτ hp' hst] at h1
              cases h1
          have hnd : ∀ (b : 𝔸) κ (p p₀ : Part 𝔸 W Fml) (Q' : Fml),
              (τ.stopThr a Q pq).pool.val s = some (Tree.node ⟨.inr .detach, b⟩ κ, p) →
              Join p₀ (hdl W b Q') p → b ≠ a := by
            intro b κ p p₀ Q' hp hjn
            have hp' := hthr hp
            by_cases hst : s = t
            · rw [hst, hM.thr_t] at hp'
              obtain ⟨e, -⟩ := Prod.mk.inj (Option.some.inj hp')
              obtain ⟨κ₁, e₁, -⟩ := Tree.bind_eq_node (fun v hv => hret v hv hst) e
              exact FJThr.not_detach hM hFτ (hsafe.safeDF hM.thr_s) e₁
            · rintro rfl
              have h1 : p.2.1.val b = some ⟨Q'⟩ := hdl_sub ⟨p₀, hjn⟩
              rw [hM.no_hdl hFτ hp' hst] at h1
              cases h1
          obtain ⟨τ', hsτ, hU'⟩ := hs.unstop hM.unst haB hF hFτ e' r' hnj hnd
          obtain ⟨σ', z₂, x', pp₁, pp₁', ps₁, hFσ, ez, hstepσ, hM', hx'⟩ :=
            FJThr.step_down_body hM hx (hsafe.safeDF hM.thr_s) hFτ hsτ hsa haB hdB hret
          obtain rfl : ρ₁ = τ'.stopThr a Q pq := hU'.1
          have ez' : z₂.1 = z.1 := ez.trans e'
          have e1 := EStep.mk (M := M) (D := D') hFσ hstepσ (by
            rw [ez']
            exact hd.mono_right (Finset.union_subset_union_left hD))
          refine Or.inl ⟨1, _, _, e1, Relation.ReflTransGen.refl,
            FSRel.stopped ?_ haD' hM' hx' (hsafe.tr (Or.inl e1))⟩
          rw [ez']
          exact names_step_sub hD
    | @done u w h1 h2 =>
      obtain ⟨w', hw', hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).step u w u' ⟨h1, h2⟩
        hstep
      exact Or.inl ⟨0, w', w', hw', Relation.ReflTransGen.refl, FSRel.done hR'.1 hR'.2⟩
  move n u w acc u' hR hmove := by
    cases hR with
    | @run D D' σ τ q a pp pp' pq ps x hD haD hM hx hsafe =>
      cases hmove with
      | @mk _ _ τ₁ _ q' B N l z' hF hmE hmv hfit' hd =>
        obtain ⟨z, hFσ, ez, -, -⟩ := hM.fits_down hF
        obtain ⟨σ₁, hmvσ, hM'⟩ := hM.move_down hF hmv
        obtain ⟨z₂', hF₂'⟩ := hfit'
        obtain ⟨z₂, hF₂, -⟩ := hM'.fits_down hF₂'
        have hmv' : (sys M sem E).move (D', σ, q) acc (D' ∪ N ∪ supp z.1, σ₁, q') :=
          EMove.mk hFσ hmE hmvσ ⟨z₂, hF₂⟩ (by
            rw [ez]
            exact hd.mono_right (Finset.union_subset_union_left hD))
        refine ⟨2, acc, _, hmv', id, FSRel.run ?_
          (Finset.mem_union_left _ (Finset.mem_union_left _ haD)) hM' hx
          (hsafe.tr (Or.inr ⟨acc, hmv'⟩))⟩
        rw [ez]
        exact names_step_sub hD
    | @stopped D D' σ τ q a pp pp' pq ps x hD haD hM hx hsafe =>
      cases hmove with
      | @mk _ _ ρ₁ _ q' B N l z hF hmE hmv hfit' hd =>
        obtain ⟨z₁, z', hFσ, e₁, hFτ, e', r'⟩ := hM.fits_stopped hF
        have ht : (τ.stopThr a Q pq).pool.val t = some (x.bind fun v => joinN a (r v), pp') :=
          (FMap.val_erase_of_ne _ hM.ne.symm).trans hM.thr_t
        obtain ⟨x₁, hx₁⟩ := hF.join_env (join_comm (join_emp (E.part q))) ht
        have hg : (E.part q).2.1.val a = none := no_hdl_of_join (join_comm hx₁) hM.hd
        have hmade : a ∉ l.made := fun h' => Finset.disjoint_left.1 hd
          (hfr _ _ _ _ _ _ hmE h') (Finset.mem_union_left _ haD)
        obtain ⟨τ₁, hmvτ, hU'⟩ := hmv.unstop hM.unst hg hmade
        obtain ⟨σ₁, hmvσ, hM'⟩ := hM.move_down hFτ hmvτ
        obtain rfl : ρ₁ = τ₁.stopThr a Q pq := hU'.1
        obtain ⟨z₂, hF₂⟩ := hfit'
        obtain ⟨z₃, -, hF₃, -, -, -, -⟩ := hM'.fits_stopped hF₂
        have hmv' : (sys M sem E).move (D', σ, q) acc (D' ∪ N ∪ supp z₁.1, σ₁, q') :=
          EMove.mk hFσ hmE hmvσ ⟨z₃, hF₃⟩ (by
            rw [e₁]
            exact hd.mono_right (Finset.union_subset_union_left hD))
        refine ⟨1, acc, _, hmv', id, FSRel.stopped ?_
          (Finset.mem_union_left _ (Finset.mem_union_left _ haD)) hM' hx
          (hsafe.tr (Or.inr ⟨acc, hmv'⟩))⟩
        rw [e₁]
        exact names_step_sub hD
    | @done u w h1 h2 =>
      obtain ⟨b', w', hw', hb, hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).move u w acc u'
        ⟨h1, h2⟩ hmove
      exact ⟨0, b', w', hw', hb, FSRel.done hR'.1 hR'.2⟩
  bot n u w hR hb := by
    cases hR with
    | @run D D' σ τ q a pp pp' pq ps x hD haD hM hx hsafe =>
      obtain ⟨s, p₁, hs⟩ := hb
      by_cases hsa : s = a
      · rw [hsa] at hs
        exact (Tree.bot_ne_node _ _
          (Prod.mk.inj (Option.some.inj (hM.thr_a.symm.trans hs))).1.symm).elim
      · exact ⟨_, Relation.ReflTransGen.refl, hM.bot_down (fun v e => Tree.bot_ne_node _ _ e.symm) hs hsa⟩
    | @stopped D D' σ τ q a pp pp' pq ps x hD haD hM hx hsafe =>
      obtain ⟨s, p₁, hs⟩ := hb
      have hsa : s ≠ a := by
        rintro rfl
        rw [show (τ.stopThr s Q pq).pool.val s = none from FMap.val_erase_self _ _] at hs
        cases hs
      exact ⟨_, Relation.ReflTransGen.refl,
        hM.bot_down (fun v e => Tree.bot_ne_node _ _ e.symm)
          ((FMap.val_erase_of_ne _ hsa).symm.trans hs) hsa⟩
    | @done u w h1 h2 =>
      refine ⟨w, Relation.ReflTransGen.refl, ?_⟩
      show w.2.1.AtBot
      rw [h2]
      exact hb

theorem FSRel.same {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : FSRel M sem E t Q κs r n u w) :
    w.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → w.2.1 = u.2.1) := by
  cases h with
  | run hD haD hM hx hsafe =>
    exact ⟨rfl, fun he => (Finset.notMem_empty t
      (Eq.mp (congrArg (t ∈ ·) he) (FMap.mem_dom_of_eq_some hM.thr_t))).elim⟩
  | stopped hD haD hM hx hsafe =>
    exact ⟨rfl, fun he => (Finset.notMem_empty t
      (Eq.mp (congrArg (t ∈ ·) he) (FMap.mem_dom_of_eq_some
        ((FMap.val_erase_of_ne _ hM.ne.symm).trans hM.thr_t)))).elim⟩
  | done h1 h2 => exact ⟨by rw [h2], fun _ => by rw [h2]⟩

theorem bf_isim [MulAction (FinPerm 𝔸) E.Q] (hW : NomSepAlg.W1 𝔸 W) :
    (sys M sem E).ISim (sys M sem E) (BFRel M sem E t Q κs r) where
  step n u w u' hR hstep := by
    cases hR with
    | @run D D' σ τ q a pp pp' pq ps x hD haD hM hx hsafe hpq hK hfit =>
      have hK' := Known.step hW (s := (D, σ, q)) hK hstep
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
          exact names_step_sub hD
        have haD' : a ∈ D ∪ N ∪ supp z.1 :=
          Finset.mem_union_left _ (Finset.mem_union_left _ haD)
        by_cases hst : s = t
        · rw [hst] at hs
          have step : ∀ (hnr : ∀ v, x ≠ Tree.ret v)
              (hns : ∀ κ, x ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ),
              (∃ m w₁ w', (sys M sem E).step (D', τ, q) w₁ ∧ (sys M sem E).SReach w₁ w' ∧
                BFRel M sem E t Q κs r m (D ∪ N ∪ supp z.1, σ₁, q) w') ∨
              ∃ m, m < 0 ∧ BFRel M sem E t Q κs r m (D ∪ N ∪ supp z.1, σ₁, q) (D', τ, q) := by
            intro hnr hns
            obtain ⟨τ', α, κ, b, pp₁, pp₁', ps₁, hxe, hstepτ, hM', -⟩ :=
              FJThr.step_par_up_of hM hx hnr hns hFτ hs haB (hsafe.safeDF hM.thr_t)
                (hdB.mono_right hD)
            have e1 := EStep.mk (M := M) (D := D') hFτ hstepτ hdis
            exact Or.inl ⟨0, _, _, e1, Relation.ReflTransGen.refl,
              BFRel.run hsub haD' hM' ((hxe ▸ hx).sub b) (hsafe.tr (Or.inl e1))
                hpq hK' (hstepτ.fits ⟨z', hFτ⟩)⟩
          rcases Tree.cases x with rfl | ⟨v, rfl⟩ | ⟨α, κ, rfl⟩
          · exact step (fun v => Tree.bot_ne_ret v) (fun κ => Tree.bot_ne_node _ κ)
          · have hM₀ := hM.mid_ret
            obtain ⟨v₁, D'', e1, e2, hD''⟩ := hM₀.finish (M := M) (E := E) (q := q) hFτ hpq D'
            rw [← ez] at hD''
            have hps : supp (𝔸 := 𝔸) pq ⊆ D := by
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
              BFRel.done ?_ rfl⟩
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
            · exact step hnr hns
            ·
              obtain ⟨κ', e⟩ := not_forall_not.1 hns
              have htt := hM.thr_t
              rw [e, Tree.bind_node] at htt
              exact absurd (hsafe.here.2.stop _ _ htt) (Set.notMem_empty _)
        · obtain ⟨τ', hstepτ, hM'⟩ := hM.step_other_up hFτ hs hst haB
          have e1 := EStep.mk (M := M) (D := D') hFτ hstepτ hdis
          exact Or.inl ⟨0, _, _, e1, Relation.ReflTransGen.refl,
            BFRel.run hsub haD' hM' hx (hsafe.tr (Or.inl e1))
              hpq hK' (hstepτ.fits ⟨z', hFτ⟩)⟩
    | @done u w h1 h2 =>
      obtain ⟨w', hw', hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).step u w u' ⟨h1, h2⟩
        hstep
      exact Or.inl ⟨0, w', w', hw', Relation.ReflTransGen.refl, BFRel.done hR'.1 hR'.2⟩
  move n u w acc u' hR hmove := by
    cases hR with
    | @run D D' σ τ q a pp pp' pq ps x hD haD hM hx hsafe hpq hK hfit =>
      have hK' := Known.move (s := (D, σ, q)) hK hmove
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
        have hmv' : (sys M sem E).move (D', τ, q) acc (D' ∪ N ∪ supp z'.1, τ₁, q') :=
          EMove.mk hFτ hmE hmvτ ⟨z₂', hF₂'⟩ (by
            rw [← ez]
            exact hd.mono_right (Finset.union_subset_union_left hD))
        refine ⟨0, acc, _, hmv', id, BFRel.run ?_
          (Finset.mem_union_left _ (Finset.mem_union_left _ haD)) hM' hx
          (hsafe.tr (Or.inr ⟨acc, hmv'⟩)) hpq hK' ⟨z₂', hF₂'⟩⟩
        rw [← ez]
        exact names_step_sub hD
    | @done u w h1 h2 =>
      obtain ⟨b', w', hw', hb, hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).move u w acc u'
        ⟨h1, h2⟩ hmove
      exact ⟨0, b', w', hw', hb, BFRel.done hR'.1 hR'.2⟩
  bot n u w hR hb := by
    cases hR with
    | @run D D' σ τ q a pp pp' pq ps x hD haD hM hx hsafe hpq hK hfit =>
      obtain ⟨s, p₁, hs⟩ := hb
      by_cases hst : s = t
      · rw [hst] at hs
        have e := (Prod.mk.inj (Option.some.inj (hM.thr_s.symm.trans hs))).1
        rcases Tree.cases x with rfl | ⟨v, rfl⟩ | ⟨α, κ, rfl⟩
        · exact ⟨_, Relation.ReflTransGen.refl, t, pp', by rw [hM.thr_t, Tree.bot_bind]⟩
        · obtain ⟨z', hFτ⟩ := hfit
          obtain ⟨v₁, D'', e1, e2, -⟩ :=
            hM.mid_ret.finish (M := M) (E := E) (q := q) hFτ hpq D'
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

theorem BFRel.same [MulAction (FinPerm 𝔸) E.Q] {n : ℕ}
    {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : BFRel M sem E t Q κs r n u w) :
    w.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → w.2.1 = u.2.1) := by
  cases h with
  | run hD haD hM hx hsafe hpq hK hfit =>
    exact ⟨rfl, fun he => (Finset.notMem_empty t
      (Eq.mp (congrArg (t ∈ ·) he) (FMap.mem_dom_of_eq_some hM.thr_s))).elim⟩
  | done h1 h2 => exact ⟨by rw [h2], fun _ => by rw [h2]⟩

end Sim

section Law

variable [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {P Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Zc Zd : Type u} {c : Tree (thrSigF 𝔸 Fml S).R Zc} {d : Tree (thrSigF 𝔸 Fml S).R Zd}
  {r : Zd → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem oneLd_lead {α : (thrSigF 𝔸 Fml S).Act}
    {κ : (thrSigF 𝔸 Fml S).R α → Tree (thrSigF 𝔸 Fml S).R X}
    {cR : Tree (thrSigF 𝔸 Fml S).R X} {D₀ : Finset 𝔸}
    {Sw : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop}
    (hstep : ∀ {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
      {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q}
      {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}, D' ⊆ D → D₀ ⊆ D' →
      Known E D (⟨T, FMap.single t (Tree.node α κ, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) q →
      Sound M sem E (D, ⟨T, FMap.single t (Tree.node α κ, p), tk, out, rest⟩, q) →
      Valid M sem E (fun _ => Set.univ) (fun _ => ∅) t
        (D', ⟨T, FMap.single t (cR, p), tk, out, rest⟩, q) →
      (sys M sem E).step (D, ⟨T, FMap.single t (Tree.node α κ, p), tk, out, rest⟩, q) u' →
      Sw u' (D', ⟨T, FMap.single t (cR, p), tk, out, rest⟩, q)) :
    (sys M sem E).Lead (sys M sem E) (OneLd M sem E t (Tree.node α κ) cR p D₀) Sw where
  step u v u' hR hs := by
    cases hR with
    | mk hD hD₀ hK hG hV => exact hstep hD hD₀ hK hG hV hs
  move u v acc u' hR hmove := by
    cases hR with
    | @mk D D' T tk out rest q hD hD₀ hK hG hV =>
      have hK' := Known.move (s := (D, _, q)) hK hmove
      have hG' := hG.move hmove
      obtain ⟨D₁, D₁', T₁, tk₁, out₁, q₁, rfl, hDD, hsub, -, hmv⟩ :=
        EMove.one_tbl (f := id) (Inv := fun _ => True) (c' := cR) (p' := p)
          (fun _ => rfl) (fun _ _ _ _ _ _ _ _ h => ⟨trivial, h⟩)
          (fun T tk out rest g z _ hF => ⟨z, (prel_one T t _ _ p tk out rest).fitsAt hF, rfl⟩)
          hD trivial hmove
      exact ⟨acc, _, hmv, id, OneLd.mk hsub (hD₀.trans (sys_move_mono hmv)) hK' hG'
        (hV.tr (Or.inr ⟨acc, hmv⟩))⟩
  bot u v hR hb := by
    cases hR with
    | mk hD hD₀ hK hG hV => exact one_not_atBot hb

theorem fork_first_runs [Nominal 𝔸 Zc] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ : Finset 𝔸} (hd : Tree.ChildStops d) (hloc : Machine.Acts (M.LocalNode Fml) c)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qc : PostT 𝔸 W Fml Zc) (Sc : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qc Sc D₀ c pc m O)
    {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
    {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q}
    (hV' : Valid M sem E (fun _ => Set.univ) (fun _ => ∅) t
      (D', ⟨T, FMap.single t (Tree.bind c fun _ => Tree.bind d r, p), tk, out, rest⟩, q))
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hD : D' ⊆ D) (hD₀ : D₀ ⊆ D')
    (hK : Known E D (⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r), p), tk,
      out, rest⟩ : Cfg 𝔸 S W Fml X) q)
    (hG : Sound M sem E
      (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r), p), tk, out, rest⟩, q))
    (hstep : (sys M sem E).step
      (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r), p), tk, out, rest⟩,
        q) u') :
    ∃ (b : 𝔸) (D₂ : Finset 𝔸) (τ : Cfg 𝔸 S W Fml X), u' = (D₂, τ, q) ∧ D ⊆ D₂ ∧
      RunsFirstNoAct M sem E b D₂ τ q c (fun _ => stopN κs) ∧
      ∀ (D₁ : Finset 𝔸) (y : Zc) (p' : Part 𝔸 W Fml),
        TRun M sem E b (fun _ => stopN κs) c (D₂, τ, q) y (D₁, τ.setThr b (stopN κs) p', q) →
        ∃ (D₁' : Finset 𝔸) (σ₁ : Cfg 𝔸 S W Fml X), D₁' ⊆ D₁ ∧
          (sys M sem E).Reach
            (D', ⟨T, FMap.single t (Tree.bind c fun _ => Tree.bind d r, p), tk, out, rest⟩, q)
            (D₁', σ₁, q) ∧
          FSRel M sem E t Q κs r 2 (D₁, τ.setThr b (stopN κs) p', q) (D₁, σ₁, q) := by
  have hK' := Known.step hW (s := (D, _, q)) hK hstep
  have hG' := hG.step hstep
  cases hstep with
  | @mk _ _ σ₁ _ s B N z hF hs hdis =>
    obtain rfl : s = t := one_thr_eq hs.mem_pool
    obtain ⟨pc, pp, pp', z₀, b, T', rfl, rfl, -, hpc, hjc, hbp, hbo, hact, hz₀, hbz, rfl⟩ :=
      hs.fork_inv (FMap.val_single_self _ _)
    obtain ⟨hbT, hjb, rfl⟩ := hact.fork_inv
    obtain rfl := hz₀.func hF.prod
    have hbt : b ≠ s := fun e => hbp (by
      rw [e]
      exact FMap.mem_dom_of_eq_some (FMap.val_single_self _ _))
    have htk : tk.val b = none := by
      cases htk : tk.val b with
      | none => rfl
      | some Q' =>
        obtain ⟨r₁, -, hr₁⟩ := hF.prod.take
          (Cfg.tok_mem_slots.2 (FMap.mem_dom_of_eq_some htk))
        rw [Cfg.part_tok_of htk] at hr₁
        exact (hbz (FMap.mem_dom_of_eq_some (runTok_sub ⟨r₁, join_comm hr₁⟩))).elim
    have hM : FJThr b s Q (Tree.bind c fun _ => Tree.bind d r)
        (Tree.bind d fun x => joinN b (r x)) (Tree.bind c fun _ => stopN κs) pp pp' pc p
        (⟨T, FMap.single s (Tree.bind c fun _ => Tree.bind d r, p), tk, out, rest⟩ :
          Cfg 𝔸 S W Fml X) _ :=
      FJThr.start (cf := Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) hbt hbT htk
        (FMap.not_mem_dom_iff.1 hbo) hjc hjb
    obtain ⟨lvl, Qc, Sc, m, O, hsafe⟩ := htot pc pp hpc hjc
    have hDτ : D ⊆ D ∪ {b} ∪ supp z₀.1 :=
      Finset.subset_union_left.trans Finset.subset_union_left
    have hbD : b ∈ D ∪ {b} ∪ supp z₀.1 :=
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self b))
    refine ⟨b, _, _, rfl, hDτ, local_first_sound_noAct hW hE hI hP hsem trivial hsafe hloc
      (fun _ => stopN κs) ((hD₀.trans hD).trans hDτ) hK' hG' hM.thr_a, fun D₁ y p' hrun => ?_⟩
    obtain ⟨D₁', σ₁, px₁, ps₁, hD₁, hrunσ, -, hM₁⟩ := FJThr.trun_down_sound hrun hM
      (hD.trans hDτ) hV'.sound
    exact ⟨D₁', σ₁, hD₁, hrunσ.srun.reach, FSRel.run (Finset.Subset.refl D₁) (hrun.names hbD)
      hM₁ hd ((hV'.reach hrunσ.srun.reach).mono (fun _ _ _ => subset_rfl)
        (fun _ _ _ => subset_rfl) hD₁)⟩

theorem fork_first_switch [Nominal 𝔸 Zc] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ G : Finset 𝔸} (hd : Tree.ChildStops d) (hloc : Machine.Acts (M.LocalNode Fml) c)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qc : PostT 𝔸 W Fml Zc) (Sc : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qc Sc D₀ c pc m O)
    {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
    {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q}
    (hV' : Valid M sem E (fun _ => Set.univ) (fun _ => ∅) t
      (D', ⟨T, FMap.single t (Tree.bind c fun _ => Tree.bind d r, p), tk, out, rest⟩, q))
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hD : D' ⊆ D) (hD₀ : D₀ ⊆ D') (hGD : G ⊆ D)
    (hK : Known E D (⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r), p), tk,
      out, rest⟩ : Cfg 𝔸 S W Fml X) q)
    (hG : Sound M sem E
      (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r), p), tk, out, rest⟩, q))
    (hstep : (sys M sem E).step
      (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r), p), tk, out, rest⟩,
        q) u') :
    ShLeB387 M sem E G u'
      (D', ⟨T, FMap.single t (Tree.bind c fun _ => Tree.bind d r, p), tk, out, rest⟩, q) := by
  obtain ⟨b, D₂, τ, rfl, hDD, hRF, hcont⟩ :=
    fork_first_runs hW hE hI hP hsem hd hloc htot hV' hD hD₀ hK hG hstep
  refine ShLeB387.of_runsFirst_noAct hRF (hGD.trans hDD) fun D₁ y p' hrun => ?_
  obtain ⟨D₁', σ₁, hD₁, hreach, hFS⟩ := hcont D₁ y p' hrun
  exact ((ShLeB387.of_poolLe (PoolLe.of_isim (fs_isim hK.env.fresh) (fun _ _ _ h => FSRel.same h)
    hFS)).fewer hD₁).of_reach hreach

theorem PoolLe.fork_first [Nominal 𝔸 Zc] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D D₁ : Finset 𝔸} (hd : Tree.ChildStops d) (hloc : Machine.Acts (M.LocalNode Fml) c)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qc : PostT 𝔸 W Fml Zc) (Sc : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qc Sc D c pc m O)
    (hD : D ⊆ D₁) {q : E.Q} {T : Tbl 𝔸 W Fml} {o : Option Fml}
    (hKL : Known E D₁ (Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p o) q)
    (hKR : Known E D₁ (Cfg.one T t (Tree.bind c fun _ => Tree.bind d r) p o) q)
    (hGL : Sound M sem E
      (D₁, Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p o, q))
    (hVR : Valid M sem E (fun _ => Set.univ) (fun _ => ∅) t
      (D₁, Cfg.one T t (Tree.bind c fun _ => Tree.bind d r) p o, q)) :
    PoolLe M sem E D₁ (Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p o)
      (Cfg.one T t (Tree.bind c fun _ => Tree.bind d r) p o) q :=
  ShLeB387.poolLe hE hsem (ShLeB387.of_lead
    (oneLd_lead (D₀ := D₁) (Sw := ShLeB387 M sem E D₁) fun hD' hD₀ hK hG hV hstep =>
      fork_first_switch hW hE hI hP hsem hd hloc htot hV hD' (hD.trans hD₀) (hD₀.trans hD')
        hK hG hstep)
    (fun _ _ h => h.same) (fun _ _ h => h)
    (OneLd.mk (Finset.Subset.refl D₁) (Finset.Subset.refl D₁) hKL hGL hVR)) hKR

theorem LeS.fork_first [Nominal 𝔸 Zc] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hd : Tree.ChildStops d) (hloc : Machine.Acts (M.LocalNode Fml) c)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qc : PostT 𝔸 W Fml Zc) (Sc : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qc Sc D c pc m O)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind c fun _ => Tree.bind d r) p) :
    LeSRev M sem (fun _ => ∅) D (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r))
      (Tree.bind c fun _ => Tree.bind d r) p :=
  ⟨hs, hs', showsLeS_iff.2 fun _ _ _ _ _ _ _ hD hSt hSp hF =>
    PoolLe.fork_first hW hE hI hP hsem hd hloc htot hD
      (hSt.known (hs.supports.mono (Finset.coe_subset.2 hD)))
      (hSt.known (hs'.supports.mono (Finset.coe_subset.2 hD)))
      (Valid.of_safeD (fun _ _ _ => subset_rfl) hs hD hSt hSp hF).sound
      (Valid.of_safeD (fun _ _ _ => subset_rfl) hs' hD hSt hSp (fits_one_iff.1 hF))⟩

theorem first_fork_runs [Nominal 𝔸 Zc] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hd : Tree.ChildStops d) (hloc : Machine.Acts (M.LocalNode Fml) c)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qc : PostT 𝔸 W Fml Zc) (Sc : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qc Sc D c pc m O)
    {D₁ : Finset 𝔸} {q : E.Q} {T : Tbl 𝔸 W Fml} {o : Option Fml}
    (hVL : Valid M sem E (fun _ => Set.univ) (fun _ => ∅) t
      (D₁, Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p o, q))
    (hD : D ⊆ D₁)
    (hKL : Known E D₁ (Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p o) q)
    (hKR : Known E D₁ (Cfg.one T t (Tree.bind c fun _ => Tree.bind d r) p o) q)
    (hSR : Sound M sem E (D₁, Cfg.one T t (Tree.bind c fun _ => Tree.bind d r) p o, q)) :
    RunsFirstNoAct M sem E t D₁ (Cfg.one T t (Tree.bind c fun _ => Tree.bind d r) p o) q c
        (fun _ => Tree.bind d r) ∧
      ∀ (D₂ : Finset 𝔸) (y : Zc) (p' : Part 𝔸 W Fml),
        TRun M sem E t (fun _ => Tree.bind d r) c
          (D₁, Cfg.one T t (Tree.bind c fun _ => Tree.bind d r) p o, q) y
          (D₂, (Cfg.one T t (Tree.bind c fun _ => Tree.bind d r) p o).setThr t (Tree.bind d r) p', q) →
        ∃ (Dτ₁ : Finset 𝔸) (τ₁ : Cfg 𝔸 S W Fml X), D₂ ⊆ Dτ₁ ∧
          (sys M sem E).Reach
            (D₁, Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p o, q) (Dτ₁, τ₁, q) ∧
          BFRel M sem E t Q κs r 0
            (Dτ₁, (Cfg.one T t (Tree.bind c fun _ => Tree.bind d r) p o).setThr t (Tree.bind d r) p', q)
            (Dτ₁, τ₁, q) := by
  obtain ⟨z, hFz⟩ := hVL.here.1.fits
  have ht₀ : (Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p o :
      Cfg 𝔸 S W Fml X).pool.val t = some (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r), p) :=
    FMap.val_single_self _ _
  obtain ⟨hPr, pc, pp, hpc, hsplit⟩ := not_thrFault_fork (hVL.sound.thread ht₀).1
  obtain ⟨lvl, Qc, Sc, m, O, hsafe⟩ := htot pc pp hpc hsplit
  have hz1 : supp z.1 ⊆ D₁ := hKL.whole_sub hsem hFz
  refine ⟨local_first_sound_noAct hW hE hI hP hsem trivial
    (Machine.SafeDTotRev.frame hsafe hsplit) hloc (fun _ => Tree.bind d r) hD hKR hSR
    (FMap.val_single_self _ _), fun D₂ y p' hrun => ?_⟩
  have hK₂ := Known.reach hW hrun.srun.reach hKR
  have hD₁₂ : D₁ ⊆ D₂ := hrun.names
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset
    (D₂ ∪ supp z.1 ∪ T.th.dom ∪ z.2.1.dom ∪ z.2.2.2.dom ∪ {t})
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at ha
  obtain ⟨⟨⟨⟨⟨haD₂, haz1⟩, haT⟩, hah⟩, har⟩, hat⟩ := ha
  have haD : a ∉ D₁ := fun h => haD₂ (hD₁₂ h)
  have hTa : T.th.val a = none := FMap.not_mem_dom_iff.1 haT
  obtain ⟨e₀, -, hpe⟩ := hFz.prod.take (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht₀))
  rw [Cfg.part_thr_of ht₀] at hpe
  have hpa : a ∉ pp.2.1.dom := FMap.not_mem_dom_iff.2
    (hdl_none_of_sub (Sub.trans ⟨pc, hsplit⟩ (Sub.of_join_left hpe)) (FMap.not_mem_dom_iff.1 hah))
  obtain ⟨pp', hpp'⟩ : ∃ pp', Join pp (hdl W a Q) pp' := ⟨_, join_hdl_of_not_mem Q hpa⟩
  have step1 := Step.fork (M := M) (sem := sem) (g := E.part q) ht₀ hPr hpc hsplit
    (show a ∉ (FMap.single t _).dom from FMap.not_mem_dom_iff.2 (by simp [hat]))
    (show a ∉ (FMap.empty : FMap 𝔸 (X × Part 𝔸 W Fml)).dom by simp)
    (TAct.fork a Q hTa hpp') hFz.prod har
  have e1 := EStep.mk (D := D₁) hFz step1
    (Finset.disjoint_singleton_left.2 fun h => (Finset.mem_union.1 h).elim haD haz1)
  have hDτ : D₁ ⊆ D₁ ∪ {a} ∪ supp z.1 :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have haDτ : a ∈ D₁ ∪ {a} ∪ supp z.1 :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self a))
  have hDτ' : D₁ ∪ {a} ∪ supp z.1 ⊆ insert a D₁ := by
    intro b hb
    simp only [Finset.mem_union, Finset.mem_singleton] at hb
    rcases hb with (h1 | h1) | h1
    · exact Finset.mem_insert_of_mem h1
    · exact h1 ▸ Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hz1 h1)
  have hM : FJThr a t Q (Tree.bind c fun _ => Tree.bind d r)
      (Tree.bind d fun x => joinN a (r x)) (Tree.bind c fun _ => stopN κs) pp pp' pc p
      (Cfg.one T t (Tree.bind c fun _ => Tree.bind d r) p o) _ :=
    FJThr.start (cf := Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) hat hTa
      (tokOne_val_of_ne hat o) rfl hsplit hpp'
  obtain ⟨Dτ₁, τ₁, px₁, ps₁, h3, h4, -, hreach, hM₁, hfit₁⟩ := FJThr.trun_up_sound hrun haD₂ hM
    hDτ hDτ' (step1.fits ⟨z, hFz⟩) (hVL.sound.step e1)
  have hreach' : (sys M sem E).Reach
      (D₁, Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p o, q) (Dτ₁, τ₁, q) :=
    (Sys.Reach.step e1).trans hreach
  have haτ₁ : a ∈ Dτ₁ := names_of_reach hreach haDτ
  have hVτ := hVL.reach hreach'
  exact ⟨Dτ₁, τ₁, h3, hreach', BFRel.run (Finset.Subset.refl Dτ₁) haτ₁ hM₁ hd hVτ
    (hM₁.fj.stop_mem hVτ.sound hM₁.thr_a) (hK₂.mono h3) hfit₁⟩

theorem PoolLe.first_fork [Nominal 𝔸 Zc] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D D₁ : Finset 𝔸} (hd : Tree.ChildStops d) (hloc : Machine.Acts (M.LocalNode Fml) c)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qc : PostT 𝔸 W Fml Zc) (Sc : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qc Sc D c pc m O)
    (hD : D ⊆ D₁) {q : E.Q} {T : Tbl 𝔸 W Fml} {o : Option Fml}
    (hKL : Known E D₁ (Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p o) q)
    (hKR : Known E D₁ (Cfg.one T t (Tree.bind c fun _ => Tree.bind d r) p o) q)
    (hVL : Valid M sem E (fun _ => Set.univ) (fun _ => ∅) t
      (D₁, Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p o, q))
    (hSR : Sound M sem E (D₁, Cfg.one T t (Tree.bind c fun _ => Tree.bind d r) p o, q)) :
    PoolLe M sem E D₁ (Cfg.one T t (Tree.bind c fun _ => Tree.bind d r) p o)
      (Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p o) q := by
  obtain ⟨hRF, hcont⟩ := first_fork_runs (κs := κs) (Q := Q) hW hE hI hP hsem hd hloc htot hVL
    hD hKL hKR hSR
  refine ShLeB387.poolLe hE hsem (ShLeB387.of_runsFirst_noAct hRF (Finset.Subset.refl D₁)
    fun D₂ y p' hrun => ?_) hKL
  obtain ⟨Dτ₁, τ₁, h3, hreach', hBF⟩ := hcont D₂ y p' hrun
  have hK₂ := Known.reach hW hrun.srun.reach hKR
  exact ShLeB387.of_reach hreach' ((ShLeB387.more hW hE hsem hK₂ hrun.names h3).trans
    (ShLeB387.of_poolLe (PoolLe.of_isim (bf_isim hW) (fun _ _ _ h => BFRel.same h) hBF)))

theorem LeS.first_fork [Nominal 𝔸 Zc] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hd : Tree.ChildStops d) (hloc : Machine.Acts (M.LocalNode Fml) c)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qc : PostT 𝔸 W Fml Zc) (Sc : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qc Sc D c pc m O)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind c fun _ => Tree.bind d r) p) :
    LeSRev M sem (fun _ => ∅) D (Tree.bind c fun _ => Tree.bind d r)
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p :=
  ⟨hs', hs, showsLeS_iff.2 fun _ _ _ _ _ _ _ hD hSt hSp hF =>
    PoolLe.first_fork hW hE hI hP hsem hd hloc htot hD
      (hSt.known (hs.supports.mono (Finset.coe_subset.2 hD)))
      (hSt.known (hs'.supports.mono (Finset.coe_subset.2 hD)))
      (Valid.of_safeD (fun _ _ _ => subset_rfl) hs hD hSt hSp (fits_one_iff.1 hF))
      (Valid.of_safeD (fun _ _ _ => subset_rfl) hs' hD hSt hSp hF).sound⟩

end Law

end Ve04d168e.SC.Pool.Proofs

end SSA
