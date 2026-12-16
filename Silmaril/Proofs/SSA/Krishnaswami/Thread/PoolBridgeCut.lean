module

public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeCut.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolBridgeCut.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg Machine

open scoped Pointwise ProdAlg

namespace Tree

variable {𝔸 : Type u} [DecidableEq 𝔸] {Fml : Type u} [Nominal 𝔸 Fml] {S : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} [Nominal 𝔸 X]

theorem proof_cut_eq_ret {c : Tree (thrSigF 𝔸 Fml S).R X} {e : End 𝔸 Fml S X} {s : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) c) (h : cut c = ret e) : c = Sum.elim ret (fun f => f.1) e := by
  rcases thr_cases c with rfl | ⟨x, rfl⟩ | ⟨k, v, κ, rfl⟩ | ⟨k, v, κ, rfl⟩
  · rw [cut_bot] at h
    exact (bot_ne_ret _ h).elim
  · rw [cut_ret] at h
    obtain rfl := ret_inj h
    rfl
  · rw [cut_node] at h
    exact (ret_ne_node _ _ _ h.symm).elim
  · rw [cut_thr] at h
    obtain rfl := ret_inj h
    exact (fs_val hs).symm

theorem proof_cut_ret_inj {c c' : Tree (thrSigF 𝔸 Fml S).R X} {e : End 𝔸 Fml S X} {s s' : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) c) (hs' : Supports (↑s' : Set 𝔸) c') (h : cut c = ret e)
    (h' : cut c' = ret e) : c = c' :=
  (proof_cut_eq_ret hs h).trans (proof_cut_eq_ret hs' h').symm

end Tree

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

omit [Infinite 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] in
theorem Cfg.proof_eq_of_hole {σ σ' : Cfg 𝔸 S W Fml X} {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {h : W}
    {k k' : Tok 𝔸 Fml} (hh : σ.hole t k = σ'.hole t k') (ht : σ.pool.val t = some (c, (h, k)))
    (ht' : σ'.pool.val t = some (c, (h, k'))) : σ = σ' := by
  have e := (Cfg.hole_val σ t k).symm.trans ((congrArg (fun τ => τ.pool.val t) hh).trans
    (Cfg.hole_val σ' t k'))
  obtain rfl : k = k' := (Prod.mk.inj (Prod.mk.inj (Option.some.inj e)).2).2
  rw [← Cfg.fill_hole ht, hh, Cfg.fill_hole ht']

section Runs

variable {E : Env 𝔸 W Fml X} {t : 𝔸}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_move_pool {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {acc : Bool}
    (h : (sys M sem E).move u acc u') : u'.2.1.pool = u.2.1.pool := by
  cases h with
  | mk _ _ hmv _ _ => exact hmv.pool_eq

theorem proof_step_seg {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hs : (sys M sem E).step u u')
    (h1 : u.2.1.pool.dom = {t}) (hne : ¬ u.2.1.AtEnd t) :
    (segSys M sem E t).step u u' ∧ u'.2.1.pool.dom = {t} := by
  cases hs with
  | @mk D σ σ' q s B N z hF hst hd =>
    replace h1 : σ.pool.dom = {t} := h1
    obtain rfl : s = t := Finset.mem_singleton.1 (h1 ▸ hst.mem_pool)
    obtain ⟨⟨c, p⟩, hc⟩ := Option.ne_none_iff_exists'.1 ((σ.pool.hdom s).1 hst.mem_pool)
    rcases Tree.thr_cases c with rfl | ⟨x, rfl⟩ | ⟨k, v, κ, rfl⟩ | ⟨k, v, κ, rfl⟩
    · exact (hst.not_bot hc).elim
    · exact (hne ⟨_, p, _, hc, Tree.cut_ret x⟩).elim
    · refine ⟨⟨k, v, κ, p, z, B, N, hc, hF, hst, hd, rfl, rfl⟩, ?_⟩
      obtain ⟨e, z', b, w', h', -, -, -, -, -, rfl⟩ := hst.base_inv hc
      show (σ.pool.insert s _).dom = {s}
      rw [FMap.dom_insert, h1, Finset.insert_eq_of_mem (Finset.mem_singleton_self s)]
    · exact (hne ⟨_, p, _, hc, Tree.cut_thr k v κ⟩).elim

theorem proof_reach_seg {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : (sys M sem E).Reach u u')
    (h1 : u.2.1.pool.dom = {t}) :
    ((segSys M sem E t).Reach u u' ∧ u'.2.1.pool.dom = {t}) ∨
      ∃ u₁, (segSys M sem E t).Reach u u₁ ∧ u₁.2.1.AtEnd t ∧ (sys M sem E).Reach u₁ u' := by
  induction h with
  | refl => exact Or.inl ⟨Sys.Reach.refl _, h1⟩
  | @tail b c _ ht ih =>
    rcases ih with ⟨hseg, hb⟩ | ⟨u₁, hseg, he, hr'⟩
    · by_cases he : b.2.1.AtEnd t
      · exact Or.inr ⟨b, hseg, he, Relation.ReflTransGen.single ht⟩
      · rcases ht with hs | ⟨acc, hm⟩
        · obtain ⟨hs', hc⟩ := proof_step_seg hs hb he
          exact Or.inl ⟨hseg.trans (Sys.Reach.step hs'), hc⟩
        · exact Or.inl ⟨hseg.trans (Sys.Reach.move (S := segSys M sem E t) hm),
            (congrArg FMap.dom (proof_move_pool hm)).trans hb⟩
    · exact Or.inr ⟨u₁, hseg, he, hr'.tail ht⟩

theorem proof_div_seg {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : (sys M sem E).Div u)
    (h1 : u.2.1.pool.dom = {t}) :
    (segSys M sem E t).Div u ∨
      ∃ u₁, (segSys M sem E t).Reach u u₁ ∧ u₁.2.2 = u.2.2 ∧ u₁.2.1.AtEnd t ∧
        (sys M sem E).Div u₁ := by
  by_cases hex : ∃ u₁, (segSys M sem E t).Reach u u₁ ∧ u₁.2.2 = u.2.2 ∧ u₁.2.1.AtEnd t ∧
      (sys M sem E).Div u₁
  · exact Or.inr hex
  · refine Or.inl ⟨fun x => (sys M sem E).Div x ∧ x.2.1.pool.dom = {t} ∧
      (segSys M sem E t).Reach u x ∧ x.2.2 = u.2.2, ⟨h, h1, Sys.Reach.refl _, rfl⟩, ?_⟩
    rintro x ⟨hd, hx1, hr, hq⟩
    have hne : ¬ x.2.1.AtEnd t := fun he => hex ⟨x, hr, hq, he, hd⟩
    rcases hd.unfold with hb | ⟨x', hs, hd'⟩
    · obtain ⟨s, p, hp⟩ := hb
      obtain rfl : s = t := Finset.mem_singleton.1 (hx1 ▸ FMap.mem_dom_of_eq_some hp)
      exact Or.inl ⟨p, hp⟩
    · obtain ⟨hs', hx1'⟩ := proof_step_seg hs hx1 hne
      have hq' : x'.2.2 = x.2.2 := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hq'⟩ := hs'
        exact hq'
      exact Or.inr ⟨x', hs', hd', hx1', hr.trans (Sys.Reach.step hs'), hq'.trans hq⟩

theorem proof_inf_seg {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : (sys M sem E).Inf u)
    (h1 : u.2.1.pool.dom = {t}) :
    (segSys M sem E t).Inf u ∨
      ∃ u₁, (segSys M sem E t).Reach u u₁ ∧ u₁.2.1.AtEnd t ∧ (sys M sem E).Inf u₁ := by
  by_cases hex : ∃ u₁, (segSys M sem E t).Reach u u₁ ∧ u₁.2.1.AtEnd t ∧ (sys M sem E).Inf u₁
  · exact Or.inr hex
  · refine Or.inl ⟨fun x => (sys M sem E).Inf x ∧ x.2.1.pool.dom = {t} ∧
      (segSys M sem E t).Reach u x, ⟨h, h1, Sys.Reach.refl _⟩, ?_⟩
    rintro x ⟨hi, hx1, hr⟩
    obtain ⟨s₁, s₂, hr₁, hm, hi₂⟩ := hi.unfold
    rcases proof_reach_seg hr₁ hx1 with ⟨hseg, hs1⟩ | ⟨u₁, hseg, he, hr'⟩
    · exact ⟨s₁, s₂, hseg, hm, hi₂, (congrArg FMap.dom (proof_move_pool hm)).trans hs1,
        (hr.trans hseg).trans (Sys.Reach.move (S := segSys M sem E t) hm)⟩
    · exact (hex ⟨u₁, hr.trans hseg, he,
        Sys.Inf.of_reach hr' (Sys.Inf.of_move hm hi₂)⟩).elim

end Runs

section Catch

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]

theorem proof_catch_reach (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ : Finset 𝔸} (hN : E.Named D₀) {u₁ u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    {Dp : Finset 𝔸} {π : FinPerm 𝔸} (hD₀ : D₀ ⊆ u₁.1) (hK : Known E u₁.1 u₁.2.1 u₁.2.2)
    (hπ : ∀ a ∈ D₀, π a = a) (h : (sys M sem E).Reach u₁ u) :
    ∃ (π' : FinPerm 𝔸) (Dp' : Finset 𝔸), (∀ a ∈ D₀, π' a = a) ∧ D₀ ⊆ u.1 ∧
      Known E u.1 u.2.1 u.2.2 ∧
      (sys M sem E).Reach (Dp, π • u₁.2.1, π • u₁.2.2) (Dp', π' • u.2.1, π' • u.2.2) := by
  obtain ⟨v, hv, hD, hK', π', hπ', rfl⟩ := (more_sim hW hE hsem hN Dp).reach
    (R := MoreRel E D₀ Dp) (v := (u₁.1.map π.toEmbedding ∪ Dp, π • u₁.2.1, π • u₁.2.2))
    ⟨hD₀, hK, π, hπ, rfl⟩ h
  obtain ⟨⟨Dw, w2⟩, hw, -, e⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).reach
    (R := fun u v => v.1 ⊆ u.1 ∧ v.2 = u.2) (v := (Dp, π • u₁.2.1, π • u₁.2.2))
    ⟨Finset.subset_union_right, rfl⟩ hv
  obtain rfl : w2 = (π' • u.2.1, π' • u.2.2) := e
  exact ⟨π', Dw, hπ', hD, hK', hw⟩

theorem proof_catch_div (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ : Finset 𝔸} (hN : E.Named D₀) {u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    {Dp : Finset 𝔸} {π : FinPerm 𝔸} (hD₀ : D₀ ⊆ u₁.1) (hK : Known E u₁.1 u₁.2.1 u₁.2.2)
    (hπ : ∀ a ∈ D₀, π a = a) (h : (sys M sem E).Div u₁) :
    (sys M sem E).Div (Dp, π • u₁.2.1, π • u₁.2.2) :=
  (fewer_sim (M := M) (sem := sem) (E := E)).div (R := fun u v => v.1 ⊆ u.1 ∧ v.2 = u.2)
    (u := (u₁.1.map π.toEmbedding ∪ Dp, π • u₁.2.1, π • u₁.2.2)) ⟨Finset.subset_union_right, rfl⟩
    ((more_sim hW hE hsem hN Dp).div (R := MoreRel E D₀ Dp) ⟨hD₀, hK, π, hπ, rfl⟩ h)

theorem proof_catch_inf (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ : Finset 𝔸} (hN : E.Named D₀) {u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    {Dp : Finset 𝔸} {π : FinPerm 𝔸} (hD₀ : D₀ ⊆ u₁.1) (hK : Known E u₁.1 u₁.2.1 u₁.2.2)
    (hπ : ∀ a ∈ D₀, π a = a) (h : (sys M sem E).Inf u₁) :
    (sys M sem E).Inf (Dp, π • u₁.2.1, π • u₁.2.2) :=
  (fewer_sim (M := M) (sem := sem) (E := E)).inf (R := fun u v => v.1 ⊆ u.1 ∧ v.2 = u.2)
    (u := (u₁.1.map π.toEmbedding ∪ Dp, π • u₁.2.1, π • u₁.2.2)) ⟨Finset.subset_union_right, rfl⟩
    ((more_sim hW hE hsem hN Dp).inf (R := MoreRel E D₀ Dp) ⟨hD₀, hK, π, hπ, rfl⟩ h)

end Catch

section Shows

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {D : Finset 𝔸}
  {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {c : Tree (thrSigF 𝔸 Fml S).R X} {h : W} {k : Tok 𝔸 Fml}
  {z₀ : Part 𝔸 W Fml}

theorem Known.proof_seg_state (hK : Known E D σ q) (ht : σ.pool.val t = some (c, (h, k)))
    (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀) :
    Supports (↑D : Set 𝔸) ((σ.hole t k, q, z₀) : (E.seg S sem).Q) := by
  obtain ⟨htD, -, hp⟩ := Cfg.supports_thr hK.pool ht
  have hk : supp k ⊆ D :=
    (show supp k ⊆ supp ((h, k) : Part 𝔸 W Fml) from
      supp_prod (𝔸 := 𝔸) h k ▸ Finset.subset_union_right).trans hp
  have hσ : Supports (↑D : Set 𝔸) (σ.hole t k) :=
    Cfg.supports_setThr hK.pool (Finset.mem_coe.2 htD) (fun π _ => Tree.smul_bot π)
      (supports_pair (fun π _ => NomSepAlg.smul_emp π) (supports_iff_supp.2 hk))
  exact supports_pair hσ (supports_pair hK.state (Cfg.supports_prod hσ
    (supports_iff_supp.2 (hK.env.supp_part subset_rfl hK.state)) hF₀.prod))

theorem Known.proof_seg
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (ht : σ.pool.val t = some (c, (h, k)))
    (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀) :
    AKnown (S := S) (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) := by
  obtain ⟨-, hc, hp⟩ := Cfg.supports_thr hK.pool ht
  exact ⟨hK.env.seg hsem, Tree.supports_cut hc,
    (show supp h ⊆ supp ((h, k) : Part 𝔸 W Fml) from
      supp_prod (𝔸 := 𝔸) h k ▸ Finset.subset_union_left).trans hp, Known.proof_seg_state hK ht hF₀⟩

theorem proof_seg_exits (hW : NomSepAlg.W1 𝔸 W) (hK : Known E D σ q)
    (ht : σ.pool.val t = some (c, (h, k))) (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀)
    {D₁ : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml X} {q₁ : E.Q}
    (hr : (segSys M sem E t).Reach (D, σ, q) (D₁, σ₁, q₁))
    {c₁ : Tree (thrSigF 𝔸 Fml S).R X} {p₁ : Part 𝔸 W Fml} {e : Tree.End 𝔸 Fml S X}
    (ht₁ : σ₁.pool.val t = some (c₁, p₁)) (he : Tree.cut c₁ = Tree.ret e) :
    ∃ (B N : Finset 𝔸) (z₁ : Part 𝔸 W Fml),
      M.AExits (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) B N e p₁.1
        (σ₁.hole t p₁.2, q₁, z₁) ∧
      D ∪ B ∪ N ⊆ D₁ ∧ Known E D₁ σ₁ q₁ ∧ FitsAt sem (σ₁.hole t p₁.2) (E.part q₁) z₁ := by
  obtain ⟨⟨Da, c₂, h₁, s₁⟩, hv, hsub, hK₁, c₁', k₁, z₁, ht₁', rfl, rfl, hF₁⟩ :=
    (seg_along (M := M) hW).reach (v := (D, Tree.cut c, h, (σ.hole t k, q, z₀)))
      ⟨subset_rfl, hK, c, k, z₀, ht, rfl, rfl, hF₀⟩ hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht₁'.symm.trans ht₁))
  obtain ⟨B, N, r, rfl⟩ := ARuns.of_reach hv
  exact ⟨B, N, z₁, r.exits he, hsub, hK₁, hF₁⟩

theorem proof_seg_covers (hW : NomSepAlg.W1 𝔸 W) (hK : Known E D σ q)
    (ht : σ.pool.val t = some (c, (h, k))) (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀)
    {D₁ : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml X} {q₁ : E.Q}
    (hr : (segSys M sem E t).Reach (D, σ, q) (D₁, σ₁, q₁)) :
    ∃ (σ₀ : Cfg 𝔸 S W Fml X) (z₁ : Part 𝔸 W Fml),
      M.ACovers (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) (σ₀, q₁, z₁) := by
  obtain ⟨⟨Da, c₂, h₁, s₁⟩, hv, -, -, c₁', k₁, z₁, -, -, rfl, -⟩ :=
    (seg_along (M := M) hW).reach (v := (D, Tree.cut c, h, (σ.hole t k, q, z₀)))
      ⟨subset_rfl, hK, c, k, z₀, ht, rfl, rfl, hF₀⟩ hr
  exact ⟨_, z₁, Da, c₂, h₁, hv⟩

theorem proof_seg_divAt (hW : NomSepAlg.W1 𝔸 W) (hK : Known E D σ q)
    (ht : σ.pool.val t = some (c, (h, k))) (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀)
    {D₁ : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml X} {q₁ : E.Q}
    (hr : (segSys M sem E t).Reach (D, σ, q) (D₁, σ₁, q₁))
    (hd : (segSys M sem E t).Div (D₁, σ₁, q₁)) :
    ∃ (σ₀ : Cfg 𝔸 S W Fml X) (z₁ : Part 𝔸 W Fml),
      M.ADivAt (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) (σ₀, q₁, z₁) := by
  obtain ⟨⟨Da, c₂, h₁, s₁⟩, hv, hR⟩ :=
    (seg_along (M := M) hW).reach (v := (D, Tree.cut c, h, (σ.hole t k, q, z₀)))
      ⟨subset_rfl, hK, c, k, z₀, ht, rfl, rfl, hF₀⟩ hr
  have hd' := (seg_along (M := M) hW).div hR hd
  obtain ⟨-, -, c₁', k₁, z₁, -, -, rfl, -⟩ := hR
  exact ⟨_, z₁, Da, c₂, h₁, hv, hd'⟩

theorem proof_seg_infs (hW : NomSepAlg.W1 𝔸 W) (hK : Known E D σ q)
    (ht : σ.pool.val t = some (c, (h, k))) (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀)
    (hi : (segSys M sem E t).Inf (D, σ, q)) :
    M.AInfs (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) :=
  (seg_along (M := M) hW).inf (v := (D, Tree.cut c, h, (σ.hole t k, q, z₀)))
    ⟨subset_rfl, hK, c, k, z₀, ht, rfl, rfl, hF₀⟩ hi

theorem proof_alongRel_start (hK : Known E D σ q) (ht : σ.pool.val t = some (c, (h, k)))
    (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀) (hf : ∃ w, Join h z₀.1 w) :
    AlongRel sem E t D (D, Tree.cut c, h, (σ.hole t k, q, z₀)) (D, σ, q) :=
  ⟨σ, q, 1, subset_rfl, hK, ⟨c, k, z₀, ht, rfl, rfl, hF₀⟩, hf, fun _ _ => rfl,
    by rw [one_smul, one_smul]⟩

theorem proof_exits_seg (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (ht : σ.pool.val t = some (c, (h, k)))
    (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀) (hf : ∃ w, Join h z₀.1 w)
    {B N : Finset 𝔸} {e : Tree.End 𝔸 Fml S X} {h₁ : W} {σ₀ : Cfg 𝔸 S W Fml X} {q₁ : E.Q}
    {z₁ : Part 𝔸 W Fml}
    (hx : M.AExits (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) B N e h₁ (σ₀, q₁, z₁)) :
    ∃ (σ₁ : Cfg 𝔸 S W Fml X) (c₁ : Tree (thrSigF 𝔸 Fml S).R X) (k₁ : Tok 𝔸 Fml)
      (π : FinPerm 𝔸) (Dp : Finset 𝔸), σ₁.pool.val t = some (c₁, (h₁, k₁)) ∧
        Tree.cut c₁ = Tree.ret e ∧ σ₁.hole t k₁ = σ₀ ∧ Known E (D ∪ B ∪ N) σ₁ q₁ ∧
        (∀ a ∈ D, π a = a) ∧ (sys M sem E).Reach (D, σ, q) (Dp, π • σ₁, π • q₁) := by
  obtain ⟨⟨Dp, σu, qu⟩, hu, σ₁, q₁', π, -, hK₁, ⟨c₁, k₁, z₁', ht₁, ec, es, -⟩, -, hπ, eu⟩ :=
    (along_seg (t := t) hW hE hI hsem hK.env).reach (proof_alongRel_start hK ht hF₀ hf) hx.runs.reach
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eu
  obtain ⟨rfl, e2⟩ := Prod.mk.inj es
  obtain ⟨rfl, -⟩ := Prod.mk.inj e2
  exact ⟨σ₁, c₁, k₁, π, Dp, ht₁, ec.symm, rfl, hK₁, hπ, hu⟩

theorem proof_covers_seg (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (ht : σ.pool.val t = some (c, (h, k)))
    (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀) (hf : ∃ w, Join h z₀.1 w)
    {σ₀ : Cfg 𝔸 S W Fml X} {q₁ : E.Q} {z₁ : Part 𝔸 W Fml}
    (hx : M.ACovers (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) (σ₀, q₁, z₁)) :
    Covers M sem E D σ q q₁ := by
  obtain ⟨D₂, c₂, h₂, hr⟩ := hx
  obtain ⟨⟨Dp, σu, qu⟩, hu, σ₁, q₁', π, -, -, ⟨c₁, k₁, z₁', -, -, es, -⟩, -, hπ, eu⟩ :=
    (along_seg (t := t) hW hE hI hsem hK.env).reach (proof_alongRel_start hK ht hF₀ hf) hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eu
  obtain ⟨-, e2⟩ := Prod.mk.inj es
  obtain ⟨rfl, -⟩ := Prod.mk.inj e2
  exact Covers.rename hE hsem hK hπ ⟨Dp, _, hu⟩

theorem proof_divAt_seg (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (ht : σ.pool.val t = some (c, (h, k)))
    (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀) (hf : ∃ w, Join h z₀.1 w)
    {σ₀ : Cfg 𝔸 S W Fml X} {q₁ : E.Q} {z₁ : Part 𝔸 W Fml}
    (hx : M.ADivAt (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) (σ₀, q₁, z₁)) :
    DivAt M sem E D σ q q₁ := by
  obtain ⟨D₂, c₂, h₂, hr, hd⟩ := hx
  obtain ⟨⟨Dp, σu, qu⟩, hu, hR⟩ :=
    (along_seg (t := t) hW hE hI hsem hK.env).reach (proof_alongRel_start hK ht hF₀ hf) hr
  have hd' := (along_seg (t := t) hW hE hI hsem hK.env).div hR hd
  obtain ⟨σ₁, q₁', π, -, -, ⟨c₁, k₁, z₁', -, -, es, -⟩, -, hπ, eu⟩ := hR
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eu
  obtain ⟨-, e2⟩ := Prod.mk.inj es
  obtain ⟨rfl, -⟩ := Prod.mk.inj e2
  exact DivAt.rename hE hsem hK hπ ⟨Dp, _, hu, hd'⟩

theorem proof_infs_seg (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (ht : σ.pool.val t = some (c, (h, k)))
    (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀) (hf : ∃ w, Join h z₀.1 w)
    (hx : M.AInfs (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀)) :
    Infs M sem E D σ q :=
  (along_seg (t := t) hW hE hI hsem hK.env).inf (proof_alongRel_start hK ht hF₀ hf) hx

end Shows

section Same

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {D : Finset 𝔸}
  {σ σ' : Cfg 𝔸 S W Fml X} {q : E.Q} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {h : W} {k : Tok 𝔸 Fml}
  {z₀ : Part 𝔸 W Fml}

theorem proof_shows_in_seg (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (ht : σ.pool.val t = some (c, (h, k)))
    (hK' : Known E D σ' q) (ht' : σ'.pool.val t = some (c', (h, k)))
    (hh : σ'.hole t k = σ.hole t k) (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀)
    (hf : ∃ w, Join h z₀.1 w)
    (hcov : ∀ s₁, M.ACovers (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) s₁ →
      M.ACovers (E.seg S sem) D (Tree.cut c') h (σ.hole t k, q, z₀) s₁)
    (hdiv : ∀ s₁, M.ADivAt (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) s₁ →
      M.ADivAt (E.seg S sem) D (Tree.cut c') h (σ.hole t k, q, z₀) s₁)
    (hinf : M.AInfs (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) →
      M.AInfs (E.seg S sem) D (Tree.cut c') h (σ.hole t k, q, z₀)) :
    (∀ D₁ σ₁ q₁, (segSys M sem E t).Reach (D, σ, q) (D₁, σ₁, q₁) →
        Covers M sem E D σ' q q₁) ∧
      (∀ D₁ σ₁ q₁, (segSys M sem E t).Reach (D, σ, q) (D₁, σ₁, q₁) →
        (segSys M sem E t).Div (D₁, σ₁, q₁) → DivAt M sem E D σ' q q₁) ∧
      ((segSys M sem E t).Inf (D, σ, q) → Infs M sem E D σ' q) := by
  have hF₀' : FitsAt sem (σ'.hole t k) (E.part q) z₀ := by rw [hh]; exact hF₀
  refine ⟨fun D₁ σ₁ q₁ hseg => ?_, fun D₁ σ₁ q₁ hseg hd => ?_, fun hi => ?_⟩
  · obtain ⟨σ₀, z₁, hx⟩ := proof_seg_covers hW hK ht hF₀ hseg
    have hx' := hcov _ hx
    rw [← hh] at hx'
    exact proof_covers_seg hW hE hI hsem hK' ht' hF₀' hf hx'
  · obtain ⟨σ₀, z₁, hx⟩ := proof_seg_divAt hW hK ht hF₀ hseg hd
    have hx' := hdiv _ hx
    rw [← hh] at hx'
    exact proof_divAt_seg hW hE hI hsem hK' ht' hF₀' hf hx'
  · have hx := hinf (proof_seg_infs hW hK ht hF₀ hi)
    rw [← hh] at hx
    exact proof_infs_seg hW hE hI hsem hK' ht' hF₀' hf hx

theorem proof_end_rel (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {ρ : Finset 𝔸 → Tree.End 𝔸 Fml S X → Tree.End 𝔸 Fml S X → W → Prop}
    (hK : Known E D σ q) (ht : σ.pool.val t = some (c, (h, k)))
    (hK' : Known E D σ' q) (ht' : σ'.pool.val t = some (c', (h, k)))
    (hh : σ'.hole t k = σ.hole t k) (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀)
    (hf : ∃ w, Join h z₀.1 w)
    (hex : ∀ (B N : Finset 𝔸) (e : Tree.End 𝔸 Fml S X) (h₁ : W) (s₁ : (E.seg S sem).Q),
      M.AExits (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) B N e h₁ s₁ →
      ∀ F : Finset 𝔸, ∃ (B' : Finset 𝔸) (e' : Tree.End 𝔸 Fml S X),
        M.AExits (E.seg S sem) D (Tree.cut c') h (σ.hole t k, q, z₀) B' N e' h₁ s₁ ∧
          Disjoint (B' \ B) F ∧ ρ (D ∪ N ∪ (B ∪ B')) e e' h₁)
    {D₁ : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml X} {q₁ : E.Q}
    (hr : (segSys M sem E t).Reach (D, σ, q) (D₁, σ₁, q₁))
    {c₁ : Tree (thrSigF 𝔸 Fml S).R X} {p₁ : Part 𝔸 W Fml} {e : Tree.End 𝔸 Fml S X}
    (ht₁ : σ₁.pool.val t = some (c₁, p₁)) (he : Tree.cut c₁ = Tree.ret e) (F : Finset 𝔸) :
    ∃ (B B' N : Finset 𝔸) (e' : Tree.End 𝔸 Fml S X) (c₁' : Tree (thrSigF 𝔸 Fml S).R X)
      (π : FinPerm 𝔸) (Dp : Finset 𝔸), D ∪ B ∪ N ⊆ D₁ ∧ Disjoint (B' \ B) F ∧
        ρ (D ∪ N ∪ (B ∪ B')) e e' p₁.1 ∧ Tree.cut c₁' = Tree.ret e' ∧ Known E D₁ σ₁ q₁ ∧
        Known E (D ∪ B' ∪ N) (σ₁.setThr t c₁' p₁) q₁ ∧ (∀ a ∈ D, π a = a) ∧
        (sys M sem E).Reach (D, σ', q) (Dp, π • σ₁.setThr t c₁' p₁, π • q₁) := by
  obtain ⟨B, N, z₁, hx, hsub, hK₁, -⟩ := proof_seg_exits hW hK ht hF₀ hr ht₁ he
  have hF₀' : FitsAt sem (σ'.hole t k) (E.part q) z₀ := by rw [hh]; exact hF₀
  obtain ⟨B', e', hx', hd, hρ⟩ := hex B N e p₁.1 _ hx F
  rw [← hh] at hx'
  obtain ⟨σ₂, c₂, k₂, π, Dp, ht₂, hc₂, hh₂, hK₂, hπ, hreach⟩ :=
    proof_exits_seg hW hE hI hsem hK' ht' hF₀' hf hx'
  obtain rfl : σ₂ = σ₁.setThr t c₂ p₁ :=
    Cfg.proof_eq_of_hole (k' := p₁.2) (hh₂.trans (Cfg.hole_setThr σ₁ t p₁.2 c₂ p₁).symm) ht₂
      (FMap.val_insert_self _ _ _)
  exact ⟨B, B', N, e', c₂, π, Dp, hsub, hd, hρ, hc₂, hK₁, hK₂, hπ, hreach⟩

theorem proof_end_catch (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (ht : σ.pool.val t = some (c, (h, k)))
    (hK' : Known E D σ' q) (ht' : σ'.pool.val t = some (c', (h, k)))
    (hh : σ'.hole t k = σ.hole t k) (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀)
    (hf : ∃ w, Join h z₀.1 w)
    (hex : ∀ N s₁ o, M.AExitsTo (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) N s₁ o →
      M.AExitsTo (E.seg S sem) D (Tree.cut c') h (σ.hole t k, q, z₀) N s₁ o)
    {u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hr : (segSys M sem E t).Reach (D, σ, q) u₁)
    (he : u₁.2.1.AtEnd t) :
    ∃ (π : FinPerm 𝔸) (Dp : Finset 𝔸), (∀ a ∈ D, π a = a) ∧ D ⊆ u₁.1 ∧
      Known E u₁.1 u₁.2.1 u₁.2.2 ∧
      (sys M sem E).Reach (D, σ', q) (Dp, π • u₁.2.1, π • u₁.2.2) := by
  obtain ⟨D₁, σ₁, q₁⟩ := u₁
  obtain ⟨c₁, p₁, e, ht₁, hce⟩ := he
  obtain ⟨B, N, z₁, hx, hsub, hK₁, hF₁⟩ := proof_seg_exits hW hK ht hF₀ hr ht₁ hce
  have hF₀' : FitsAt sem (σ'.hole t k) (E.part q) z₀ := by rw [hh]; exact hF₀
  have kn : AKnown (S := S) (E.seg S sem) D (Tree.cut c') h (σ.hole t k, q, z₀) := by
    rw [← hh]
    exact hK'.proof_seg hsem ht' hF₀'
  obtain ⟨B', hx', -, -⟩ :=
    AExitsTo.exact hE kn hx.disjoint ∅ (hex N _ _ ⟨B, e, p₁.1, hx, rfl⟩)
  rw [← hh] at hx'
  obtain ⟨σ₂, c₂, k₂, π, Dp, ht₂, hc₂, hh₂, hK₂, hπ, hreach⟩ :=
    proof_exits_seg hW hE hI hsem hK' ht' hF₀' hf hx'
  -- the two pools at the end are the same
  obtain rfl := Tree.proof_cut_ret_inj (Cfg.supports_thr hK₂.pool ht₂).2.1
    (Cfg.supports_thr hK₁.pool ht₁).2.1 hc₂ hce
  obtain rfl := Cfg.proof_eq_of_hole hh₂ ht₂ ht₁
  exact ⟨π, Dp, hπ, (Finset.subset_union_left.trans Finset.subset_union_left).trans hsub, hK₁,
    hreach⟩

theorem proof_shows_of_cut (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (ht : σ.pool.val t = some (c, (h, k)))
    (hK' : Known E D σ' q) (ht' : σ'.pool.val t = some (c', (h, k)))
    (hh : σ'.hole t k = σ.hole t k) (h1 : σ.pool.dom = {t})
    (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀) (hf : ∃ w, Join h z₀.1 w)
    (hex : ∀ N s₁ o, M.AExitsTo (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) N s₁ o →
      M.AExitsTo (E.seg S sem) D (Tree.cut c') h (σ.hole t k, q, z₀) N s₁ o)
    (hcov : ∀ s₁, M.ACovers (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) s₁ →
      M.ACovers (E.seg S sem) D (Tree.cut c') h (σ.hole t k, q, z₀) s₁)
    (hdiv : ∀ s₁, M.ADivAt (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) s₁ →
      M.ADivAt (E.seg S sem) D (Tree.cut c') h (σ.hole t k, q, z₀) s₁)
    (hinf : M.AInfs (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) →
      M.AInfs (E.seg S sem) D (Tree.cut c') h (σ.hole t k, q, z₀)) :
    (∀ σ₂ q₂, Ends M sem E D σ q σ₂ q₂ → Ends M sem E D σ' q σ₂ q₂) ∧
      (∀ q₂, Covers M sem E D σ q q₂ → Covers M sem E D σ' q q₂) ∧
      (∀ q₂, DivAt M sem E D σ q q₂ → DivAt M sem E D σ' q q₂) ∧
      (Infs M sem E D σ q → Infs M sem E D σ' q) := by
  obtain ⟨hin₁, hin₂, hin₃⟩ :=
    proof_shows_in_seg hW hE hI hsem hK ht hK' ht' hh hF₀ hf hcov hdiv hinf
  have hcatch := fun {u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
      (hr : (segSys M sem E t).Reach (D, σ, q) u₁) (he : u₁.2.1.AtEnd t) =>
    proof_end_catch hW hE hI hsem hK ht hK' ht' hh hF₀ hf hex hr he
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro σ₂ q₂ ⟨hemp, D₂, hr⟩
    rcases proof_reach_seg (t := t) hr h1 with ⟨-, hone⟩ | ⟨u₁, hseg, he, hr'⟩
    · exact (Finset.singleton_ne_empty t (hone.symm.trans hemp)).elim
    · obtain ⟨π, Dp, hπ, hD, hK₁, hreach⟩ := hcatch hseg he
      obtain ⟨π', Dp', hπ', -, -, hreach'⟩ :=
        proof_catch_reach hW hE hsem hK.env (Dp := Dp) hD hK₁ hπ hr'
      refine Ends.rename hE hsem hK' hπ' ⟨?_, Dp', hreach.trans hreach'⟩
      rw [Cfg.smul_pool, FMap.smul_dom, hemp, Finset.map_empty]
  · rintro q₂ ⟨D₂, σ₂, hr⟩
    rcases proof_reach_seg (t := t) hr h1 with ⟨hseg, -⟩ | ⟨u₁, hseg, he, hr'⟩
    · exact hin₁ _ _ _ hseg
    · obtain ⟨π, Dp, hπ, hD, hK₁, hreach⟩ := hcatch hseg he
      obtain ⟨π', Dp', hπ', -, -, hreach'⟩ :=
        proof_catch_reach hW hE hsem hK.env (Dp := Dp) hD hK₁ hπ hr'
      exact Covers.rename hE hsem hK' hπ' ⟨Dp', _, hreach.trans hreach'⟩
  · rintro q₂ ⟨D₂, σ₂, hr, hd⟩
    rcases proof_reach_seg (t := t) hr h1 with ⟨hseg, hone⟩ | ⟨u₁, hseg, he, hr'⟩
    · rcases proof_div_seg (t := t) hd hone with hd' | ⟨⟨D₁, σ₁, q₁⟩, hseg', hq, he, hd'⟩
      · exact hin₂ _ _ _ hseg hd'
      · obtain rfl : q₁ = q₂ := hq
        obtain ⟨π, Dp, hπ, hD, hK₁, hreach⟩ := hcatch (hseg.trans hseg') he
        exact DivAt.rename hE hsem hK' hπ
          ⟨Dp, _, hreach, proof_catch_div hW hE hsem hK.env hD hK₁ hπ hd'⟩
    · obtain ⟨π, Dp, hπ, hD, hK₁, hreach⟩ := hcatch hseg he
      obtain ⟨π', Dp', hπ', hD', hK₂, hreach'⟩ :=
        proof_catch_reach hW hE hsem hK.env (Dp := Dp) hD hK₁ hπ hr'
      exact DivAt.rename hE hsem hK' hπ'
        ⟨Dp', _, hreach.trans hreach', proof_catch_div hW hE hsem hK.env hD' hK₂ hπ' hd⟩
  · intro hi
    rcases proof_inf_seg (t := t) hi h1 with hi' | ⟨u₁, hseg, he, hi'⟩
    · exact hin₃ hi'
    · obtain ⟨π, Dp, hπ, hD, hK₁, hreach⟩ := hcatch hseg he
      exact Sys.Inf.of_reach hreach (proof_catch_inf hW hE hsem hK.env hD hK₁ hπ hi')

end Same

section Bridge

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}

theorem proof_one_start
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {q : E.Q} {t : 𝔸} {T : Tbl 𝔸 W Fml}
    {o : Option Fml}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c') (hS : Start E D T t p o q)
    (hfit : Fits sem (Cfg.one T t c p o) (E.part q)) :
    ∃ z₀ : Part 𝔸 W Fml, Known E D (Cfg.one T t c p o) q ∧ Known E D (Cfg.one T t c' p o) q ∧
      (Cfg.one T t c p o : Cfg 𝔸 S W Fml X).pool.val t = some (c, (p.1, p.2)) ∧
      (Cfg.one T t c' p o : Cfg 𝔸 S W Fml X).pool.val t = some (c', (p.1, p.2)) ∧
      (Cfg.one T t c' p o : Cfg 𝔸 S W Fml X).hole t p.2 = (Cfg.one T t c p o).hole t p.2 ∧
      FitsAt sem ((Cfg.one T t c p o).hole t p.2) (E.part q) z₀ ∧ (∃ w, Join p.1 z₀.1 w) ∧
      (E.seg S sem).Named D ∧
      Supports (↑D : Set 𝔸) (((Cfg.one T t c p o).hole t p.2, q, z₀) : (E.seg S sem).Q) := by
  obtain ⟨z, hF⟩ := hfit
  have hK : Known E D (Cfg.one T t c p o) q := hS.known hc
  have ht : (Cfg.one T t c p o : Cfg 𝔸 S W Fml X).pool.val t = some (c, (p.1, p.2)) :=
    FMap.val_single_self _ _
  obtain ⟨z₀, hF₀, hj, -⟩ := hF.hole ht
  exact ⟨z₀, hK, hS.known hc', ht, FMap.val_single_self _ _,
    by simp [Cfg.hole, Cfg.one, Cfg.setThr, fmap_single_insert], hF₀, ⟨z.1, hj⟩, hS.env.seg hsem,
    Known.proof_seg_state hK ht hF₀⟩

theorem ShowsLeS.proof_of_cut (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c') (href : M.RefNom D (Tree.cut c) (Tree.cut c') p.1) :
    ShowsLeS M sem Sp D c c' p := by
  have key : ∀ (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D' : Finset 𝔸) (q : E.Q)
      (t : 𝔸) (T : Tbl 𝔸 W Fml) (o : Option Fml), D ⊆ D' → Start E D' T t p o q →
      Fits sem (Cfg.one T t c p o) (E.part q) →
      (∀ σ₂ q₂, Ends M sem E D' (Cfg.one T t c p o) q σ₂ q₂ →
        Ends M sem E D' (Cfg.one T t c' p o) q σ₂ q₂) ∧
      (∀ q₂, Covers M sem E D' (Cfg.one T t c p o) q q₂ →
        Covers M sem E D' (Cfg.one T t c' p o) q q₂) ∧
      (∀ q₂, DivAt M sem E D' (Cfg.one T t c p o) q q₂ →
        DivAt M sem E D' (Cfg.one T t c' p o) q q₂) ∧
      (Infs M sem E D' (Cfg.one T t c p o) q → Infs M sem E D' (Cfg.one T t c' p o) q) := by
    intro E _ D' q t T o hD hS hfit
    obtain ⟨z₀, hK, hK', ht, ht', hh, hF₀, hf, hN, hq⟩ := proof_one_start hsem
      (hc.mono (Finset.coe_subset.2 hD)) (hc'.mono (Finset.coe_subset.2 hD)) hS hfit
    exact proof_shows_of_cut hW hE hI hsem hK ht hK' ht' hh rfl hF₀ hf
      (fun N s₁ o => href.exits _ D' _ hD hN hq hf N s₁ o)
      (fun s₁ => href.covers _ D' _ hD hN hq hf s₁)
      (fun s₁ => href.divAt _ D' _ hD hN hq hf s₁) (href.infs _ D' _ hD hN hq hf)
  exact ⟨fun E _ D' q t T o hD hS _ hfit σ₂ q₂ => (key E D' q t T o hD hS hfit).1 σ₂ q₂,
    fun E _ D' q t T o hD hS _ hfit q₂ => (key E D' q t T o hD hS hfit).2.1 q₂,
    fun E _ D' q t T o hD hS _ hfit q₂ => (key E D' q t T o hD hS hfit).2.2.1 q₂,
    fun E _ D' q t T o hD hS _ hfit => (key E D' q t T o hD hS hfit).2.2.2⟩

theorem LeS.proof_of_cut (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c') (hs : M.SafeD sem (fun _ => Set.univ) Sp D c p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D c' p)
    (href : M.RefNom D (Tree.cut c) (Tree.cut c') p.1) : LeS M sem Sp D c c' p :=
  ⟨hs, hs', ShowsLeS.proof_of_cut hW hE hI hsem hc hc' href⟩

theorem EquivS.proof_of_cut (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c') (hs : M.SafeD sem (fun _ => Set.univ) Sp D c p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D c' p)
    (hag : M.AgreeNom D (Tree.cut c) (Tree.cut c') p.1) : EquivS M sem Sp D c c' p :=
  ⟨LeS.proof_of_cut hW hE hI hsem hc hc' hs hs' (agreeNom_iff.1 hag).1,
    LeS.proof_of_cut hW hE hI hsem hc' hc hs' hs (agreeNom_iff.1 hag).2⟩

theorem Equiv.proof_of_agreeNom (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {c c' : Tree S.R X} (hp : supp p ⊆ D) (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c') (hs : SafeRet M sem D (Tree.thrF c) p)
    (hs' : SafeRet M sem D (Tree.thrF c') p) (hag : M.AgreeNom D c c' p.1) :
    Equiv M sem D (Tree.thrF c) (Tree.thrF c') p := by
  have hp1 : supp p.1 ⊆ D :=
    (show supp p.1 ⊆ supp p from supp_prod (𝔸 := 𝔸) p.1 p.2 ▸ Finset.subset_union_left).trans hp
  have hd : FunSupports (↑D : Set 𝔸)
      (fun x : X => (Tree.ret (.inl x) : Tree S.R (Tree.End 𝔸 Fml S X))) :=
    fun π _ x => Tree.smul_ret π _
  have hcut : M.AgreeNom D (Tree.cut (Tree.thrF c : Tree (thrSigF 𝔸 Fml S).R X))
      (Tree.cut (Tree.thrF c')) p.1 := by
    rw [Tree.cut_thrF, Tree.cut_thrF]
    exact AgreeNom.bind hE hI hW hc hc' hp1 hd hd hag fun x h' _ => AgreeNom.refl _ _ _
  exact EquivS.proof_of_cut hW hE hI hsem (Tree.thrF_supports hc) (Tree.thrF_supports hc') hs hs' hcut

end Bridge

end Pool

end SSA
