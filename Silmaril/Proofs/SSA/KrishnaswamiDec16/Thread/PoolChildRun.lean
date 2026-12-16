module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolForkJoin.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLocalFirst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolChildRun.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}

variable {a t : 𝔸} {Q : Fml} {pp pp' : Part 𝔸 W Fml} {cs ct ca : Tree (thrSigF 𝔸 Fml S).R X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem FJThr.proof_start {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml} {out : FMap 𝔸 (X × Part 𝔸 W Fml)}
    {rest : Part 𝔸 W Fml} {cf : Tree (thrSigF 𝔸 Fml S).R X}
    {p pc : Part 𝔸 W Fml} (hat : a ≠ t) (hTa : T.th.val a = none) (htk : tk.val a = none)
    (hout : out.val a = none) (hsplit : Join pc pp p) (hd : Join pp (hdl W a Q) pp') :
    FJThr a t Q cs ct ca pp pp' pc p
      (⟨T, FMap.single t (cs, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X)
      (((((⟨T, FMap.single t (cf, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X).setThr a
        ca pc).withTbl (T.thIns a (Q, .running))).setThr t ct pp').setTok a Q) where
  fj := ⟨rfl, hTa, by
      show (FMap.single t _).val a = none
      simp [hat],
    fun s hst hsa => by
      show (((FMap.single t _).insert a _).insert t _).val s = (FMap.single t _).val s
      rw [FMap.val_insert_of_ne _ hst, FMap.val_insert_of_ne _ hsa]
      simp [hst],
    FMap.val_insert_self _ _ _, htk, fun s hsa => FMap.val_insert_of_ne _ hsa _, rfl, hout, rfl⟩
  thr_s := FMap.val_single_self _ _
  thr_t := FMap.val_insert_self _ _ _
  thr_a := (FMap.val_insert_of_ne _ hat _).trans (FMap.val_insert_self _ _ _)
  split := hsplit
  hd := hd
  ne := hat

omit [Infinite 𝔸] in
theorem proof_names_step_sub {D D' Z N : Finset 𝔸} (h : D' ⊆ D) : D' ∪ N ∪ Z ⊆ D ∪ N ∪ Z :=
  Finset.union_subset_union_left (Finset.union_subset_union_left h)

omit [Infinite 𝔸] in
theorem proof_names_safe_sub (D Z N : Finset 𝔸) : D ∪ Z ∪ N ⊆ D ∪ (Z ∪ N) ∪ Z := by
  rw [Finset.union_assoc]
  exact Finset.subset_union_left

variable {Zc : Type u} {k k' : Zc → Tree (thrSigF 𝔸 Fml S).R X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem TRun.proof_names {s : 𝔸} {x : Tree (thrSigF 𝔸 Fml S).R Zc}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {y : Zc} (h : TRun M sem E s k x u y u') :
    u.1 ⊆ u'.1 := by
  induction h with
  | ret y u => exact Finset.Subset.refl _
  | step _ _ _ _ _ _ _ _ ih =>
    exact (Finset.subset_union_left.trans Finset.subset_union_left).trans ih

theorem FJThr.proof_trun_down {x : Tree (thrSigF 𝔸 Fml S).R Zc}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {y : Zc} (h : TRun M sem E a k' x u y u') :
    ∀ {σ : Cfg 𝔸 S W Fml X} {D' : Finset 𝔸} {px ps : Part 𝔸 W Fml},
      FJThr a t Q (x.bind k) ct (x.bind k') pp pp' px ps σ u.2.1 → D' ⊆ u.1 →
      M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D' (x.bind k) ps →
      ∃ (D₁' : Finset 𝔸) (σ₁ : Cfg 𝔸 S W Fml X) (px₁ ps₁ : Part 𝔸 W Fml), D₁' ⊆ u'.1 ∧
        TRun M sem E t k x (D', σ, u.2.2) y (D₁', σ₁, u.2.2) ∧ u'.2.2 = u.2.2 ∧
        FJThr a t Q (k y) ct (k' y) pp pp' px₁ ps₁ σ₁ u'.2.1 ∧
        M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D₁' (k y) ps₁ := by
  induction h with
  | ret y u =>
    intro σ D' px ps hM hD hsafe
    rw [Tree.ret_bind, Tree.ret_bind] at hM
    rw [Tree.ret_bind] at hsafe
    exact ⟨D', σ, px, ps, hD, TRun.ret y _, rfl, hM, hsafe⟩
  | @step D τ q z' k₀ v₀ κ p e B b w' h' y u' hF ht he hpe hact hj' hd hrest ih =>
    intro σ D' px ps hM hD hsafe
    have hM' : FJThr a t Q ((Tree.node ⟨.inl k₀, v₀⟩ κ).bind k) ct
        ((Tree.node ⟨.inl k₀, v₀⟩ κ).bind k') pp pp' px ps σ τ := hM
    have hD' : D' ⊆ D := hD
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
    obtain ⟨h₂, hh₂, hsafe₂⟩ := (hsafe.unfold.base k₀ v₀ (fun b => (κ b).bind k)
      (Tree.bind_node _ _ _) eσ.1 z.1 hpeσ.1).2 B b w' hact'
      (hdσ.mono_right Finset.subset_union_left)
    obtain rfl : h₂ = ht' := join_cancel hh₂ hj₂
    have hM₂ : FJThr a t Q ((κ b).bind k) ct ((κ b).bind k') pp pp' (h', p.2) (h₂, ps.2)
        (σ.setThr t ((κ b).bind k) (h₂, ps.2)) (τ.setThr a ((κ b).bind k') (h', p.2)) :=
      ⟨(hM'.fj.setThr_left hM'.ne _ _).setThr_right _ _, FMap.val_insert_self _ _ _,
        (FMap.val_insert_of_ne _ hM'.ne.symm _).trans hM'.thr_t, FMap.val_insert_self _ _ _,
        ⟨hht', hM'.split.2⟩, hM'.hd, hM'.ne⟩
    obtain ⟨D₁', σ₁, px₁, ps₁, hD₁, hrun, eq, hM₁, hsafe₁⟩ := ih hM₂
      (show D' ∪ (supp z.1 ∪ supp (b, w')) ∪ supp z.1 ⊆
          D ∪ (supp z'.1 ∪ supp (b, w')) ∪ supp z'.1 by
        rw [ez]
        exact proof_names_step_sub hD')
      (hsafe₂.weaken (proof_names_safe_sub _ _ _) (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))
    exact ⟨D₁', σ₁, px₁, ps₁, hD₁, TRun.step hFσ hM'.thr_s heσ hpeσ hact' hj₂ hdσ hrun, eq, hM₁,
      hsafe₁⟩

theorem FJThr.proof_trun_up {x : Tree (thrSigF 𝔸 Fml S).R Zc}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {y : Zc} (h : TRun M sem E t k x u y u') :
    ∀ {τ : Cfg 𝔸 S W Fml X} {Dτ : Finset 𝔸} {px ps : Part 𝔸 W Fml}, a ∉ u'.1 →
      FJThr a t Q (x.bind k) ct (x.bind k') pp pp' px ps u.2.1 τ → u.1 ⊆ Dτ →
      Dτ ⊆ insert a u.1 → Fits sem τ (E.part u.2.2) →
      M.SafeDRev sem (fun _ => ∅) (fun _ => sem Q) Dτ (x.bind k') px →
      ∃ (Dτ₁ : Finset 𝔸) (τ₁ : Cfg 𝔸 S W Fml X) (px₁ ps₁ : Part 𝔸 W Fml), u'.1 ⊆ Dτ₁ ∧
        Dτ₁ ⊆ insert a u'.1 ∧ u'.2.2 = u.2.2 ∧
        (sys M sem E).Reach (Dτ, τ, u.2.2) (Dτ₁, τ₁, u.2.2) ∧
        FJThr a t Q (k y) ct (k' y) pp pp' px₁ ps₁ u'.2.1 τ₁ ∧ Fits sem τ₁ (E.part u.2.2) ∧
        M.SafeDRev sem (fun _ => ∅) (fun _ => sem Q) Dτ₁ (k' y) px₁ := by
  induction h with
  | ret y u =>
    intro τ Dτ px ps _ hM hD hDτ hfit hsa
    rw [Tree.ret_bind, Tree.ret_bind] at hM
    rw [Tree.ret_bind] at hsa
    exact ⟨Dτ, τ, px, ps, hD, hDτ, rfl, Sys.Reach.refl _, hM, hfit, hsa⟩
  | @step D σ q z k₀ v₀ κ p e B b w' h' y u' hF ht he hpe hact hj' hd hrest ih =>
    intro τ Dτ px ps haf hM hD hDτ hfit hsa
    have hM' : FJThr a t Q ((Tree.node ⟨.inl k₀, v₀⟩ κ).bind k) ct
        ((Tree.node ⟨.inl k₀, v₀⟩ κ).bind k') pp pp' px ps σ τ := hM
    have hD' : D ⊆ Dτ := hD
    have hDτ' : Dτ ⊆ insert a D := hDτ
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans hM'.thr_s))
    obtain ⟨z', hFτ⟩ : Fits sem τ (E.part q) := hfit
    obtain ⟨z₀, hF₀, ez, -, -⟩ := hM'.fits_down hFτ
    obtain rfl : z₀ = z := hF₀.prod.func hF.prod
    obtain ⟨eτ, heτ, hpeτ⟩ := Cfg.take_thr hFτ.prod hM'.thr_a
    have h1 : Join px.1 eτ.1 z₀.1 := by rw [ez]; exact hpeτ.1
    obtain ⟨f, hf, hpf⟩ := join_assoc hM'.split.1 hpe.1
    obtain rfl : f = eτ.1 := join_cancel (join_comm hpf) (join_comm h1)
    -- the step does not make the id of the child
    have hBn : B ⊆ u'.1 := by
      obtain ⟨O, -, -, hBs, -⟩ := hact
      refine (hBs.trans ?_).trans (hrest.proof_names)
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
    obtain ⟨h₂, hh₂, hsa₂⟩ := (hsa.unfold.base k₀ v₀ (fun b => (κ b).bind k')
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
    obtain ⟨Dτ₁, τ₁, px₁, ps₁, h3, h4, eq, hreach, hM₁, hfit₁, hsa₁⟩ := ih haf hM₂
      (show D ∪ (supp z₀.1 ∪ supp (b, w')) ∪ supp z₀.1 ⊆
          Dτ ∪ (supp z'.1 ∪ supp (b, w')) ∪ supp z'.1 by
        rw [← ez]
        exact proof_names_step_sub hD')
      (show Dτ ∪ (supp z'.1 ∪ supp (b, w')) ∪ supp z'.1 ⊆
          insert a (D ∪ (supp z₀.1 ∪ supp (b, w')) ∪ supp z₀.1) by
        rw [← ez, ← Finset.insert_union, ← Finset.insert_union]
        exact proof_names_step_sub hDτ')
      (step1.fits ⟨z', hFτ⟩)
      (hsa₂.weaken (proof_names_safe_sub _ _ _) (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))
    exact ⟨Dτ₁, τ₁, px₁, ps₁, h3, h4, eq, (Sys.Reach.step e1).trans hreach, hM₁, hfit₁, hsa₁⟩

end Pool

end SSA
