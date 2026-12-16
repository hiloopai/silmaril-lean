module

public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitPred.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/UnitPred.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Tree

variable {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} {Fml : Type u} {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Fml] [Nominal 𝔸 X]

theorem proof_funSupports_unEnd (s : Set 𝔸) :
    FunSupports s (unEnd : Tree.End 𝔸 Fml S X → Tree S.R X) := fun π _ e => by
  cases e with
  | inl x => simp only [unEnd, Sum.elim_inl, Tree.smul_ret, Sum.smul_inl]
  | inr t => simp only [unEnd, Sum.elim_inr, Tree.smul_bot, Sum.smul_inr]

theorem proof_supports_exits {s : Set 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} (h : Supports s c) :
    Supports s (exits c) := by
  have := Tree.supports_bind (Tree.supports_cut h) (proof_funSupports_unEnd (Fml := Fml) (S := S)
    (X := X) s)
  rwa [Set.union_self] at this

theorem proof_exits_bot : exits (⊥ : Tree (thrSigF 𝔸 Fml S).R X) = ⊥ := by
  rw [exits, Tree.cut_bot, Tree.bot_bind]

theorem proof_exits_ret (x : X) : exits (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) = Tree.ret x := by
  rw [exits, Tree.cut_ret, Tree.ret_bind]
  rfl

theorem proof_exits_node (k : S.Kind) (v : S.Arg k) (κ : S.Ret k → Tree (thrSigF 𝔸 Fml S).R X) :
    exits (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) =
      Tree.node (⟨k, v⟩ : S.Act) fun b => exits (κ b) := by
  rw [exits, Tree.cut_node, Tree.bind_node]
  rfl

theorem proof_thrF_exits_node (k : S.Kind) (v : S.Arg k) (κ : S.Ret k → Tree (thrSigF 𝔸 Fml S).R X) :
    (Tree.thrF (exits (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ)) :
        Tree (thrSigF 𝔸 Fml S).R X) =
      Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) fun b => Tree.thrF (exits (κ b)) := by
  rw [proof_exits_node, Tree.thrF_node_mk]

end Tree

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem RoU.proof_of_equivS (h : EquivSRev M sem Sp D c c' p) (hr : RoU M sem Sp D c p) :
    RoU M sem Sp D c' p := by
  rcases hr with ⟨x, hx⟩ | h0
  · exact Or.inl ⟨x, h.symm.trans hx⟩
  · exact Or.inr (h.symm.trans h0)

theorem EquivSRev.proof_roU_iff (h : EquivSRev M sem Sp D c c' p) :
    RoU M sem Sp D c p ↔ RoU M sem Sp D c' p :=
  ⟨RoU.proof_of_equivS h, RoU.proof_of_equivS h.symm⟩

theorem DetU.proof_of_equivS (h : EquivSRev M sem Sp D c c' p) (hd : DetU M sem Sp D c p) :
    DetU M sem Sp D c' p := by
  obtain ⟨c₀, hs, hΨ, he⟩ := hd
  exact ⟨c₀, hs, hΨ, h.symm.trans he⟩

theorem EquivSRev.proof_detU_iff (h : EquivSRev M sem Sp D c c' p) :
    DetU M sem Sp D c p ↔ DetU M sem Sp D c' p :=
  ⟨DetU.proof_of_equivS h, DetU.proof_of_equivS h.symm⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem NbU.proof_of_shows (h : ShowsLeS M sem Sp D c' c p) (h' : ShowsLeS M sem Sp D c c' p)
    (hn : NbU M sem Sp D c p) : NbU M sem Sp D c' p := by
  intro E _ D₁ q t T o hD hK hS hF q' hcov
  have hF' : Fits sem (Cfg.one T t c p o) (E.part q) := fits_one_iff.1 hF
  rcases hn E D₁ q t T o hD hK hS hF' q' (h.covers E D₁ q t T o hD hK hS hF q' hcov) with
    ⟨σ', he⟩ | hd
  · exact Or.inl ⟨σ', h'.ends E D₁ q t T o hD hK hS hF' σ' q' he⟩
  · exact Or.inr (h'.divAt E D₁ q t T o hD hK hS hF' q' hd)

theorem EquivSRev.proof_nbU_iff (h : EquivSRev M sem Sp D c c' p) :
    NbU M sem Sp D c p ↔ NbU M sem Sp D c' p :=
  ⟨NbU.proof_of_shows h.2.shows h.1.shows, NbU.proof_of_shows h.1.shows h.2.shows⟩

theorem RoU.proof_of_roSeg (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hp : supp p.1 ⊆ D) (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D c p)
    (hro : M.RoSeg D c p.1) : RoU M sem Sp D c p := by
  have hc := hs.supports
  rcases hro.cases hE hW hP hc hp with h0 | ⟨x, hx⟩
  · refine Or.inr (EquivSRev.of_cut hW hE hI hsem hc (fun π _ => Tree.smul_bot π) hs
      (Machine.safeD_botRev _ _ _ _) ?_)
    rw [Tree.cut_bot]
    exact h0
  · have hxs : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) :=
      fun π hπ => by
        rw [Tree.smul_ret, Machine.supports_of_agree_inl hI hW hc hp hx π hπ]
    refine Or.inl ⟨x, EquivSRev.of_cut hW hE hI hsem hc hxs hs
      (Machine.safeD_retRev hxs trivial) ?_⟩
    rw [Tree.cut_ret]
    exact hx

theorem proof_safeD_thrF_exits (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D c p)
    (he : M.EndsIn (fun _ => Set.univ) D c p.1) :
    M.SafeDRev sem (fun _ => Set.univ) Sp D (Tree.thrF (Tree.exits c)) p := by
  refine ⟨fun Q₁ Sp₁ D₁ c₁ p₁ => ∃ c : Tree (thrSigF 𝔸 Fml S).R X, Q₁ = (fun _ => Set.univ) ∧
      c₁ = Tree.thrF (Tree.exits c) ∧ M.SafeDRev sem (fun _ => Set.univ) Sp₁ D₁ c p₁ ∧
      M.EndsIn (fun _ => Set.univ) D₁ c p₁.1, ⟨c, rfl, rfl, hs, he⟩, ?_⟩
  rintro _ Sp D _ p ⟨c, rfl, rfl, hs, he⟩
  have hsup : Supports (↑D : Set 𝔸) (Tree.thrF (Tree.exits c) : Tree (thrSigF 𝔸 Fml S).R X) :=
    Tree.thrF_supports (Tree.proof_supports_exits hs.supports)
  rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨⟨k | k, v⟩, κ, rfl⟩
  · rw [Tree.proof_exits_bot, Tree.thrF_bot]
    exact Machine.safeDF_botRev
  · rw [Tree.proof_exits_ret, Tree.thrF_ret] at hsup ⊢
    exact Machine.safeDF_retRev hsup trivial
  · have e := Tree.proof_thrF_exits_node (Fml := Fml) k v κ
    rw [e] at hsup ⊢
    refine Machine.safeDF_baseRev hsup fun g w hj => ?_
    obtain ⟨hnf, hst⟩ := hs.unfold.base k v κ rfl g w hj
    refine ⟨hnf, fun B b w' hstep hd => ?_⟩
    obtain ⟨h', hj', hr⟩ := hst B b w' hstep hd
    exact ⟨h', hj', κ b, rfl, rfl, hr, he.step hj hstep hd hj'⟩
  · exact he.not_thr.elim

theorem DetU.proof_of_ends (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hp : supp p.1 ⊆ D) (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D c p)
    (hΨ : M.psiDet (Tree.End 𝔸 Fml S X) D (Tree.cut c) p.1)
    (he : M.EndsIn (fun _ => Set.univ) D c p.1) : DetU M sem Sp D c p := by
  have hc := hs.supports
  have hcc := Tree.supports_cut (𝔸 := 𝔸) hc
  have hun : FunSupports (↑D : Set 𝔸) (Tree.unEnd : Tree.End 𝔸 Fml S X → Tree S.R X) :=
    Tree.proof_funSupports_unEnd _
  have hc₀ : Supports (↑D : Set 𝔸) (Tree.exits c) := Tree.proof_supports_exits hc
  refine ⟨Tree.exits c, hc₀, ?_, EquivSRev.of_cut hW hE hI hsem hc (Tree.thrF_supports hc₀) hs
    (proof_safeD_thrF_exits hs he) ?_⟩
  · -- `Ψ_det` of the first segment with its exits as results
    refine Machine.psiDet_bind hE hI hW hP hcc hun hΨ fun D' z h' hx => ?_
    obtain ⟨x, rfl, -⟩ := he D' z h' hx
    exact Machine.psiDet_ret D' x h'
  · -- the two first segments agree along frames
    rw [Tree.cut_thrF, Tree.exits, Tree.bind_assoc]
    have h1 : M.AgreeNom D (Tree.bind (Tree.cut c) Tree.ret)
        (Tree.bind (Tree.cut c) fun e =>
          Tree.bind (Tree.unEnd e) fun x => Tree.ret (Sum.inl x)) p.1 := by
      refine Machine.AgreeNom.bind hE hI hW hcc hcc hp (fun π _ e => Tree.smul_ret π e)
        (fun π hπ e => ?_) (Machine.AgreeNom.refl _ _ _) fun e h' hx => ?_
      · rw [Tree.smul_bind, hun π hπ]
        congr 1
        funext x
        rw [Tree.smul_ret, Sum.smul_inl, smul_inv_smul]
      · obtain ⟨E, _, D₁, q, B, N, q', hD₁, hN, hq, hfit, hex⟩ := hx
        obtain ⟨D', h₁, hend, -, -⟩ := Machine.AExits.segEnd hI hW hP hex
          ⟨hN, hcc.mono (Finset.coe_subset.2 hD₁), hp.trans hD₁, hq⟩ hD₁ hcc
          (Machine.psiDet_safe hΨ) (join_emp p.1)
        obtain ⟨x, rfl, -⟩ := he D' e h₁ hend
        simp only [Tree.unEnd, Sum.elim_inl, Tree.ret_bind]
        exact Machine.AgreeNom.refl _ _ _
    rwa [Tree.bind_ret] at h1

section Nb

variable {E : Env 𝔸 W Fml X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_keeps_bot {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s t : 𝔸} {B N : Finset 𝔸}
    {p : Part 𝔸 W Fml} (h : Step M sem σ g s B N σ')
    (ht : σ.pool.val t = some ((⊥ : Tree (thrSigF 𝔸 Fml S).R X), p)) :
    σ'.pool.val t = some ((⊥ : Tree (thrSigF 𝔸 Fml S).R X), p) := by
  have hts : t ≠ s := fun e => h.not_bot (e ▸ ht)
  have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
  cases h <;>
    simp_all [Cfg.setThr, Cfg.withTbl, Cfg.dropThr, Cfg.putOut, Cfg.setRest, Cfg.setTok,
      Cfg.dropTok, FMap.val_insert]
  rename_i a _ _ _ _ _ _ _ _ _ _
  rintro rfl
  simp_all

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_reach_keeps_bot {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {t : 𝔸} {p : Part 𝔸 W Fml}
    (h : (sys M sem E).Reach u u')
    (ht : u.2.1.pool.val t = some ((⊥ : Tree (thrSigF 𝔸 Fml S).R X), p)) :
    u'.2.1.pool.val t = some ((⊥ : Tree (thrSigF 𝔸 Fml S).R X), p) := by
  induction h with
  | refl => exact ht
  | tail _ hbc ih =>
    rcases hbc with hs | ⟨acc, hm⟩
    · obtain ⟨hFz, hst, hd⟩ := hs
      exact hst.proof_keeps_bot ih
    · obtain ⟨hFz, hmv, hm, hfit, hd⟩ := hm
      rw [hm.pool_eq]
      exact ih

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem proof_nbU_bot (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸) (p : Part 𝔸 W Fml) :
    NbU M sem Sp D (⊥ : Tree (thrSigF 𝔸 Fml S).R X) p := by
  intro E _ D₁ q t T o _ _ _ _ q' hcov
  obtain ⟨D', σ', hr⟩ := hcov
  have hb := proof_reach_keeps_bot (t := t) (p := p) hr (FMap.val_single_self _ _)
  exact Or.inr ⟨D', σ', hr, fun s => s.2.1.AtBot, ⟨t, p, hb⟩, fun s hs => Or.inl hs⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_reach_ret {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {t : 𝔸} {x : X} {p : Part 𝔸 W Fml}
    (h : (sys M sem E).Reach u u') (hF : Fits sem u.2.1 (E.part u.2.2))
    (ht : u.2.1.pool.dom = ∅ ∨ u.2.1.pool = FMap.single t (Tree.ret x, p)) :
    Fits sem u'.2.1 (E.part u'.2.2) ∧
      (u'.2.1.pool.dom = ∅ ∨ u'.2.1.pool = FMap.single t (Tree.ret x, p)) := by
  induction h with
  | refl => exact ⟨hF, ht⟩
  | tail _ hbc ih =>
    obtain ⟨ihF, iht⟩ := ih
    rcases hbc with hs | ⟨acc, hm⟩
    · obtain ⟨hFz, hst, hd⟩ := hs
      refine ⟨hst.fits ihF, Or.inl ?_⟩
      have hm := hst.mem_pool
      rcases iht with h0 | h1
      · rw [h0] at hm
        exact (Finset.notMem_empty _ hm).elim
      · dsimp only at h1
        rw [h1, FMap.dom_single, Finset.mem_singleton] at hm
        subst hm
        obtain ⟨-, -, rfl⟩ := hst.ret_inv (by rw [h1]; exact FMap.val_single_self _ _)
        simp [Cfg.dropThr, Cfg.putOut, h1]
    · obtain ⟨hFz, hmv, hm, hfit, hd⟩ := hm
      refine ⟨hfit, ?_⟩
      rw [hm.pool_eq]
      exact iht

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem proof_nbU_ret (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸) (x : X)
    (p : Part 𝔸 W Fml) : NbU M sem Sp D (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) p := by
  intro E _ D₁ q t T o _ _ _ hF q' hcov
  obtain ⟨D', σ', hr⟩ := hcov
  obtain ⟨hF', ht'⟩ := proof_reach_ret (t := t) (x := x) (p := p) hr hF (Or.inr rfl)
  rcases ht' with h0 | h1
  · exact Or.inl ⟨σ', h0, D', hr⟩
  · dsimp only at h1
    obtain ⟨z, hz⟩ := hF'
    have hst : Step M sem σ' (E.part q') t ∅ ∅ ((σ'.dropThr t).putOut t x p) :=
      Step.ret (by rw [h1]; exact FMap.val_single_self _ _)
    refine Or.inl ⟨(σ'.dropThr t).putOut t x p, ?_, _, hr.tail (Or.inl
      (EStep.mk hz hst (Finset.disjoint_empty_left _)))⟩
    simp [Cfg.dropThr, Cfg.putOut, h1]

end Nb

section ByPred

theorem EquivSRev.proof_unitP_iff (h : EquivSRev M sem Sp D c c' p) (π : Pred) :
    UnitP M sem Sp π D c p ↔ UnitP M sem Sp π D c' p := by
  cases π
  · exact h.proof_roU_iff
  · exact h.proof_detU_iff
  · exact h.proof_nbU_iff

end ByPred

end Pool

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem PiSafeRev.proof_ends_exits {Ψ : M.SegPred}
    {gen : (thrSigF 𝔸 Fml S).Act → Part 𝔸 W Fml → Prop}
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    (hs : M.PiSafeRev sem Ψ gen Q (fun _ => ∅) D c p)
    (hgen : ∀ (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k) (p : Part 𝔸 W Fml),
      gen ⟨.inr k, v⟩ p → k = .stop) :
    M.EndsIn (fun _ => Set.univ) D c p.1 := by
  have hF := hs.unfold
  intro D' e h' hx
  cases e with
  | inl x => exact ⟨x, rfl, trivial⟩
  | inr t =>
    obtain ⟨hg, hn⟩ := hF.node D' t h' hx
    obtain ⟨k, v, κ, e⟩ := hx.thr_of_cut hF.sup
    obtain rfl := hgen k v _ (hg _ _ e)
    rw [e] at hn
    exact (hn.stop κ rfl).elim

end Machine

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem RoU.proof_of_piSafe (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} (hp : supp p.1 ⊆ D)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D c p)
    (hπ : M.PiSafeRev sem M.psiRo (thrGen .ro) Q (fun _ => ∅) D c p) :
    RoU M sem (fun _ => ∅) D c p :=
  RoU.proof_of_roSeg hW hE hI hP hsem hp hs
    ⟨hπ.unfold.seg, fun D' e h' hx => by
      obtain ⟨x, rfl, -⟩ := hπ.proof_ends_exits (fun _ _ _ hg => thrGen_ro hg) D' e h' hx
      exact ⟨x, rfl⟩⟩

end Pool

end SSA
