module

public import Silmaril.SSA.KrishnaswamiForwardHeap.Product.PoolLazyFwdEnv.Thms
public import Silmaril.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyFwdTok.Thms
public import Silmaril.SSA.KrishnaswamiPoolScript.Thread.PoolSidesOne.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdEnvOldA.lean
   Revision f0941925ff744392f35ff862be1fee22e9cd6ad8. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Vf0941925.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_feo_map_congr
    {𝔸 : Type u} [DecidableEq 𝔸]
    {A : Finset 𝔸} {π ρ : FinPerm 𝔸} (h : ∀ a ∈ A, π a = ρ a) :
    A.map π.toEmbedding = A.map ρ.toEmbedding := by
  ext b
  simp only [Finset.mem_map, FinPerm.toEmbedding_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, (h a ha).symm⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, h a ha⟩

theorem proof_feo_bstep_least (_hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hI : M.NoInvent)
    {σ₂ σ₂' : Cfg 𝔸 S W Fml X} {t : 𝔸} {B N s : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (h : BStep M sem σ₂ t B N l σ₂') (hσ : Supports (↑s : Set 𝔸) σ₂) :
    ∃ N₀ : Finset 𝔸, N₀ ⊆ s ∪ B ∪ l.names ∧ BStep M sem σ₂ t B N₀ l σ₂' := by
  cases h with
  | @base k v κ p g₀ w B N b w' h' hs₂ hnf hjw hact hjw' hdv hN =>
    have hact' := hact
    obtain ⟨hts, hc, hp⟩ := Cfg.supports_thr hσ hs₂
    have hv : supp v ⊆ s :=
      supp_subset (Tree.supports_node_arg (S := thrSigF 𝔸 Fml S) (k := Sum.inl k) hc)
    obtain ⟨O, hO, hmem, hBsub, hBw⟩ := hact
    obtain ⟨O₂, hO₂, hmem₂⟩ := (hM ⟨k, v⟩).move hnf hjw hO hmem hBsub
      (by rw [ActSig.supp_act]; exact hdv) hBw hjw' (join_emp p.1) (join_emp h')
      (by rw [NomSepAlg.supp_emp]; exact Finset.disjoint_empty_right _)
    have h1 := hI _ _ O₂ hO₂ _ hmem₂
    rw [Res.supp_mk, ActSig.supp_act] at h1
    have ep : supp (𝔸 := 𝔸) p = supp p.1 ∪ supp p.2 := supp_prod p.1 p.2
    have hbh : supp (𝔸 := 𝔸) (b, h') ⊆ s ∪ B := by
      intro x hx
      by_cases hxB : x ∈ B
      · exact Finset.mem_union_right _ hxB
      · rcases Finset.mem_union.1 (h1 (Finset.mem_sdiff.2 ⟨hx, hxB⟩)) with h2 | h2
        · exact Finset.mem_union_left _ (hv h2)
        · exact Finset.mem_union_left _ (hp (ep ▸ Finset.mem_union_left _ h2))
    rw [supp_prod] at hbh
    refine ⟨supp b ∪ supp h', hbh.trans Finset.subset_union_left,
      BStep.base hs₂ hnf hjw hact' hjw' hdv (Finset.Subset.refl _)⟩
  | fork hs₂ hP hpc hsplit hap hao hact =>
    exact ⟨_, (Finset.subset_union_right (s₁ := s)).trans Finset.subset_union_left,
      BStep.fork hs₂ hP hpc hsplit hap hao hact⟩
  | stop hs₂ htok hpQ => exact ⟨∅, Finset.empty_subset _, BStep.stop hs₂ htok hpQ⟩
  | stopRest hs₂ htok hpQ hj =>
    exact ⟨∅, Finset.empty_subset _, BStep.stopRest hs₂ htok hpQ hj⟩
  | ret hs₂ => exact ⟨∅, Finset.empty_subset _, BStep.ret hs₂⟩
  | node hs₂ hn hact =>
    refine ⟨_, ?_, BStep.node hs₂ hn hact⟩
    cases hn with
    | join => exact (Finset.subset_union_right (s₁ := {_})).trans Finset.subset_union_right
    | detach => exact Finset.empty_subset _
    | newlock =>
      exact Finset.subset_union_right.trans Finset.subset_union_left
    | acquire => exact (Finset.subset_union_right (s₁ := {_})).trans Finset.subset_union_right
    | release => exact Finset.empty_subset _
    | destroy => exact (Finset.subset_union_right (s₁ := {_})).trans Finset.subset_union_right

theorem proof_feo_step_N {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {B N s : Finset 𝔸}
    (h : Step M sem σ g t B N σ') (hσ : Supports (↑s : Set 𝔸) σ)
    (hna : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      σ.pool.val t ≠ some (Tree.node ⟨.inl k, v⟩ κ, p)) :
    N ⊆ s ∪ B := by
  cases h with
  | base ht => exact absurd ht (hna _ _ _ _)
  | fork => exact Finset.subset_union_right
  | stop => exact Finset.empty_subset _
  | stopRest => exact Finset.empty_subset _
  | ret => exact Finset.empty_subset _
  | join ht hact =>
    cases hact with
    | join a Q pq hj hth hj' =>
      exact (ThrE.supp_of_stopped (Tbl.supports_th (Cfg.supports_tbl hσ) hth).2.2).trans
        Finset.subset_union_left
  | detach => exact Finset.empty_subset _
  | newlock => exact Finset.subset_union_right
  | acquire ht hact =>
    cases hact with
    | acquire ℓ cl r hh hj hlk hj₁ hj' =>
      exact (LockE.supp_of_free (Tbl.supports_lk (Cfg.supports_tbl hσ) hlk).2.2).trans
        Finset.subset_union_left
  | release => exact Finset.empty_subset _
  | destroy ht hact =>
    cases hact with
    | destroy ℓ R r hj hlk hj' =>
      exact (LockE.supp_of_free (Tbl.supports_lk (Cfg.supports_tbl hσ) hlk).2.2).trans
        Finset.subset_union_left

variable {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]

theorem proof_feo_lbThr_apart {o o' : LibSt 𝔸 S W Fml X E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (h : SSA.SC.Pool.LbThr M sem E o B N l o') (hfr : o'.free = o.free) :
    o'.free = o.free ∧ Disjoint B o.free := by
  refine ⟨hfr, ?_⟩
  cases h with
  | out _ _ _ _ => exact Finset.sdiff_disjoint
  | own _ _ _ _ => exact Finset.sdiff_disjoint

theorem proof_feo_lbThr_least (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hI : M.NoInvent)
    {o o' : LibSt 𝔸 S W Fml X E.Q} {B N s : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (h : SSA.SC.Pool.LbThr M sem E o B N l o') (hfr : o'.free = o.free)
    (hs : Supports (↑s : Set 𝔸) o.pool) :
    ∃ N₀ : Finset 𝔸, N₀ ⊆ s ∪ B ∪ l.names ∧ SSA.SC.Pool.LbThr M sem E o B N₀ l o' := by
  cases h with
  | @out σ₂ σ₂' g₁ g₁' q t B₀ N V P l hbs hmade hnew hprod =>
    simp only at hfr hs
    have hBV : B₀ \ V = B₀ := by
      refine Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_left.2 fun a ha haV => ?_)
      have : a ∈ V \ B₀ := by rw [hfr]; exact haV
      exact (Finset.mem_sdiff.1 this).2 ha
    obtain ⟨N₀, hN₀, hbs₀⟩ := proof_feo_bstep_least hW hM hI hbs hs
    refine ⟨N₀, by rw [hBV]; exact hN₀, SSA.SC.Pool.LbThr.out hbs₀ hmade hnew hprod⟩
  | @own σ₂ σ₂' g₁ g₁' q t B₀ N V P hst hna hnew hprod =>
    simp only at hfr hs
    have hBV : B₀ \ V = B₀ := by
      refine Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_left.2 fun a ha haV => ?_)
      have : a ∈ V \ B₀ := by rw [hfr]; exact haV
      exact (Finset.mem_sdiff.1 this).2 ha
    refine ⟨N, ?_, SSA.SC.Pool.LbThr.own hst hna hnew hprod⟩
    rw [hBV]
    exact (proof_feo_step_N hst hs hna).trans Finset.subset_union_left

theorem proof_feo_lbThr_noFree {o o' : LibSt 𝔸 S W Fml X E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (h : SSA.SC.Pool.LbThr M sem E o B N l o') (hfr : o'.free = o.free) :
    SSA.SC.Pool.LbThr M sem E (LibSt.noFree o) B N l (LibSt.noFree o') := by
  cases h with
  | @out σ₂ σ₂' g₁ g₁' q t B₀ N V P l hbs hmade hnew hprod =>
    simp only at hfr
    have hBV : B₀ \ V = B₀ := by
      refine Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_left.2 fun a ha haV => ?_)
      have : a ∈ V \ B₀ := by rw [hfr]; exact haV
      exact (Finset.mem_sdiff.1 this).2 ha
    obtain ⟨s₀, hs₀a, hs₀b, -⟩ := hnew
    have h1 := SSA.SC.Pool.LbThr.out (E := E) (g₁ := g₁) (V := ∅) (P := P) hbs hmade
      ⟨s₀, hs₀a, hs₀b, by simp⟩ hprod
    rw [Finset.sdiff_empty, Finset.empty_sdiff] at h1
    rw [hBV]
    exact h1
  | @own σ₂ σ₂' g₁ g₁' q t B₀ N V P hst hna hnew hprod =>
    simp only at hfr
    have hBV : B₀ \ V = B₀ := by
      refine Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_left.2 fun a ha haV => ?_)
      have : a ∈ V \ B₀ := by rw [hfr]; exact haV
      exact (Finset.mem_sdiff.1 this).2 ha
    obtain ⟨s₀, hs₀a, hs₀b, -⟩ := hnew
    have h1 := SSA.SC.Pool.LbThr.own (E := E) (g₁ := g₁) (V := ∅) (P := P) hst hna
      ⟨s₀, hs₀a, hs₀b, by simp⟩ hprod
    rw [Finset.sdiff_empty, Finset.empty_sdiff] at h1
    show SSA.SC.Pool.LbThr M sem E ⟨σ₂, g₁, q, ∅, P⟩ (B₀ \ V) N .quiet ⟨σ₂', g₁', q, ∅, P ∪ B₀⟩
    rw [hBV]
    exact h1

theorem proof_feo_lbThr_pool (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hI : M.NoInvent)
    {o o' : LibSt 𝔸 S W Fml X E.Q} {B N s : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (h : SSA.SC.Pool.LbThr M sem E o B N l o') (hfr : o'.free = o.free)
    (hs : Supports (↑s : Set 𝔸) o.pool) :
    Supports (↑(s ∪ B ∪ l.given) : Set 𝔸) o'.pool ∧ o'.env = o.env := by
  cases h with
  | @out σ₂ σ₂' g₁ g₁' q t B₀ N V P l hbs hmade hnew hprod =>
    simp only at hfr hs ⊢
    have hBV : B₀ \ V = B₀ := by
      refine Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_left.2 fun a ha haV => ?_)
      have : a ∈ V \ B₀ := by rw [hfr]; exact haV
      exact (Finset.mem_sdiff.1 this).2 ha
    rw [hBV]
    exact ⟨(hbs.supports hW hM hI hs).1, trivial⟩
  | @own σ₂ σ₂' g₁ g₁' q t B₀ N V P hst hna hnew hprod =>
    simp only at hfr hs ⊢
    have hBV : B₀ \ V = B₀ := by
      refine Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_left.2 fun a ha haV => ?_)
      have : a ∈ V \ B₀ := by rw [hfr]; exact haV
      exact (Finset.mem_sdiff.1 this).2 ha
    rw [hBV]
    refine ⟨(hst.supports_made hW hI hM hs fun k v κ p hp => absurd hp (hna k v κ p)).mono
      (Finset.coe_subset.2 Finset.subset_union_left), trivial⟩

theorem proof_feo_tkn_tact {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T g l T' g') (hm : l.made = ∅) : tkn g' ⊆ tkn g ∪ l.given := by
  cases h with
  | fork a Q _ _ => simp [Lbl.made] at hm
  | stop a Q pq _ _ hj =>
    exact (tkn_subset_of_join (join_comm hj)).trans Finset.subset_union_left
  | join a Q pq hj _ hj' =>
    rw [tkn_join hj']
    refine Finset.union_subset ((tkn_subset_of_join hj).trans Finset.subset_union_left) ?_
    exact (tkn_subset_supp pq).trans Finset.subset_union_right
  | detach a Q e hj _ _ _ =>
    exact (tkn_subset_of_join hj).trans Finset.subset_union_left
  | newlock ℓ R pR _ _ _ _ _ => simp [Lbl.made] at hm
  | acquire ℓ cl r _ hj _ hj₁ hj' =>
    rw [tkn_join hj', tkn_join hj₁, tkn_cell]
    have hℓ : ℓ ∈ tkn g := by
      rw [tkn_join hj, tkn_cell]; exact Finset.mem_union_right _ (Finset.mem_singleton_self ℓ)
    refine Finset.union_subset (Finset.union_subset
      ((tkn_subset_of_join hj).trans Finset.subset_union_left)
      (Finset.singleton_subset_iff.2 (Finset.mem_union_left _ hℓ))) ?_
    exact (tkn_subset_supp r).trans Finset.subset_union_right
  | release ℓ cl pR _ hj _ _ hj₀ hj' =>
    rw [tkn_join hj', tkn_cell]
    have hℓ : ℓ ∈ tkn g := by
      rw [tkn_join hj, tkn_cell]; exact Finset.mem_union_right _ (Finset.mem_singleton_self ℓ)
    refine Finset.union_subset ?_ (Finset.singleton_subset_iff.2 (Finset.mem_union_left _ hℓ))
    exact ((tkn_subset_of_join (join_comm hj₀)).trans (tkn_subset_of_join hj)).trans
      Finset.subset_union_left
  | destroy ℓ R r hj _ hj' =>
    rw [tkn_join hj']
    refine Finset.union_subset ((tkn_subset_of_join hj).trans Finset.subset_union_left) ?_
    exact (tkn_subset_supp r).trans Finset.subset_union_right

theorem proof_feo_tkn_eact {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : EAct sem T g l T' g') (hm : l.made = ∅) : tkn g' ⊆ tkn g ∪ l.given := by
  cases h with
  | fork a Q _ _ => simp [Lbl.made] at hm
  | stop a Q pq hj _ hact =>
    exact (proof_feo_tkn_tact hact hm).trans
      (Finset.union_subset_union (tkn_subset_of_join hj) subset_rfl)
  | gone a Q pq hj _ _ =>
    exact (tkn_subset_of_join hj).trans Finset.subset_union_left
  | node _ hact => exact proof_feo_tkn_tact hact hm

theorem proof_feo_tkn_mvOk {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : MvOk sem g l g') (hm : l.made = ∅) (hc : ∀ t x p o, l ≠ .cont t x p o) :
    tkn g' ⊆ tkn g ∪ l.given := by
  cases l with
  | quiet =>
    have e : g'.2 = g.2 := h
    rw [tkn_congr e]; exact Finset.subset_union_left
  | node l =>
    obtain ⟨T, T', hact⟩ := h
    exact proof_feo_tkn_eact hact hm
  | cont t x p o => exact absurd rfl (hc t x p o)

theorem proof_feo_round_move
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u} {Zr : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr]
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {τz : Zr → Z} {π : FinPerm 𝔸} {σr σr' : Cfg 𝔸 S W Fml Zr}
    {σ : Cfg 𝔸 S W Fml Z} {g g' : Part 𝔸 W Fml} {lb : MvLbl 𝔸 W Fml Zr} {l₀ : MvLbl 𝔸 W Fml Y}
    (hR : RoundPool τz (π • σr) σ) (htbl : (π • σr).toTbl = σ.toTbl)
    (hl : LRel NoRes lb l₀) (hmv : Move sem σr g lb σr' g') :
    ∃ (lz : MvLbl 𝔸 W Fml Z) (σ' : Cfg 𝔸 S W Fml Z), LRel NoRes lz (π • l₀) ∧
      Move sem σ (π • g) lz σ' (π • g') ∧ RoundPool τz (π • σr') σ' ∧
      (π • σr').toTbl = σ'.toTbl := by
  have hpd : (π • σr).pool.dom = σ.pool.dom := by
    ext t; rw [FMap.mem_dom_iff, FMap.mem_dom_iff, hR.pool t]
    cases (π • σr).pool.val t <;> simp
  have hod : (π • σr).out.dom = σ.out.dom := by
    ext t; rw [FMap.mem_dom_iff, FMap.mem_dom_iff, hR.out t]
    cases (π • σr).out.val t <;> simp
  cases hl with
  | cont _ _ _ h => exact h.elim
  | quiet =>
    cases hmv with
    | quiet h =>
      refine ⟨.quiet, σ, .quiet, Move.quiet ?_, hR, htbl⟩
      show (π • g').2 = (π • g).2
      rw [Prod.smul_snd, Prod.smul_snd, h]
  | node l₁ =>
    cases hmv with
    | node hact hn =>
      rename_i T'
      refine ⟨.node (π • l₁), σ.withTbl (π • T'), .node _, Move.node ?_ ?_, ?_, rfl⟩
      · rw [← htbl]; exact hact.smul hsem π
      · rw [Lbl.new_smul, ← hpd, ← hod, Cfg.smul_pool, Cfg.smul_out, FMap.smul_dom,
          FMap.smul_dom, ← Finset.map_union]
        exact (Finset.disjoint_map _).2 hn
      · exact ⟨hR.pool, hR.out, hR.tok, hR.rest⟩

end SSA.Vf0941925.SC.Pool
