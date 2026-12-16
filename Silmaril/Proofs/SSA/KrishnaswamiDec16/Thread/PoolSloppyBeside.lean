module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppyBeside.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSloppyBeside.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

section Tree

variable {sem : Fml → Set (Part 𝔸 W Fml)} {σ : Cfg 𝔸 S W Fml X} {t : 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p g z : Part 𝔸 W Fml}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Cfg.proof_slots_setThr_tree (ht : σ.pool.val t = some (c, p)) :
    (σ.setThr t c' p).slots = σ.slots := by
  have hd := Cfg.dom_setThr_tree (c' := c') ht
  unfold Cfg.slots
  rw [hd]
  rfl

theorem Cfg.proof_part_setThr_tree (ht : σ.pool.val t = some (c, p)) (g : Part 𝔸 W Fml) :
    (σ.setThr t c' p).part g = σ.part g := by
  funext i
  cases i with
  | thr a =>
    by_cases ha : a = t
    · subst ha
      simp [Cfg.part, Cfg.setThr, FMap.val_insert_self, ht]
    · simp [Cfg.part, Cfg.setThr, FMap.val_insert_of_ne _ ha]
  | _ => rfl

theorem proof_prod_setThr_tree (ht : σ.pool.val t = some (c, p)) :
    BigJoin ((σ.setThr t c' p).part g) (σ.setThr t c' p).slots z ↔
      BigJoin (σ.part g) σ.slots z := by
  rw [Cfg.proof_slots_setThr_tree ht, Cfg.proof_part_setThr_tree ht]

theorem proof_fitsAt_setThr_tree (ht : σ.pool.val t = some (c, p)) :
    FitsAt sem (σ.setThr t c' p) g z ↔ FitsAt sem σ g z := by
  have hd := Cfg.dom_setThr_tree (c' := c') ht
  constructor
  · intro h
    exact ⟨(proof_prod_setThr_tree ht).1 h.prod, h.agree, h.good, by
      have := h.out
      rw [hd] at this
      exact this⟩
  · intro h
    exact ⟨(proof_prod_setThr_tree ht).2 h.prod, h.agree, h.good, by
      rw [hd]
      exact h.out⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Cfg.proof_stopPost_congr {σ σ' : Cfg 𝔸 S W Fml X} {t : 𝔸}
    (h : σ'.tok.val t = σ.tok.val t) : σ'.stopPost sem t = σ.stopPost sem t := by
  unfold Cfg.stopPost
  rw [h]

end Tree

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

section Exchange

variable {K K' : KMap 𝔸} {t : 𝔸} {σ σ₀ τ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml}

theorem Exch.proof_transfer (hx : Exch M sem K t σ σ₀) (hp : τ.pool.val t = σ.pool.val t)
    (hk : τ.tok.val t = σ.tok.val t) (hK : K.get t ⊆ K'.get t) :
    σ₀ = σ ∨ ∃ (c c' : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      σ.pool.val t = some (c, p) ∧ σ₀ = σ.setThr t c' p ∧
        Exch M sem K' t τ (τ.setThr t c' p) := by
  cases hx with
  | same => exact Or.inl rfl
  | @swap c c' p ht hthr hch hsafe =>
    refine Or.inr ⟨c, c', p, ht, rfl, Exch.swap (hp.trans ht) hthr ?_ ?_⟩
    · rw [Cfg.proof_stopPost_congr hk]
      exact hch.mono hK
    · rw [Cfg.proof_stopPost_congr hk]
      exact hsafe.weaken hK (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ _ hq => hq)

theorem Exch.proof_split_right {σ₁ σ₂ : Cfg 𝔸 S W Fml X} {g₁ : Part 𝔸 W Fml}
    (hx : Exch M sem K t σ σ₀) (hsp : Split σ σ₁ σ₂) (ht₂ : t ∈ σ₂.pool.dom)
    (hK : K.get t ⊆ K'.get t) (hside : BigJoin (σ₂.part g) σ₂.slots g₁) :
    ∃ σ₀₂, Exch M sem K' t σ₂ σ₀₂ ∧ Split σ₀ σ₁ σ₀₂ ∧ BigJoin (σ₀₂.part g) σ₀₂.slots g₁ ∧
      σ₀₂.pool.dom = σ₂.pool.dom ∧ σ₀₂.out = σ₂.out := by
  obtain ⟨cp, hcp⟩ := FMap.mem_dom_iff.1 ht₂
  have hp : σ₂.pool.val t = σ.pool.val t := hcp.trans (hsp.pool.right hcp).symm
  rcases hx.proof_transfer hp (hsp.tok_right ht₂) hK with rfl | ⟨c₁, c₁', p₁, hσt, rfl, hx₂⟩
  · exact ⟨σ₂, Exch.same, hsp, hside, rfl, rfl⟩
  · have ht₂' : σ₂.pool.val t = some (c₁, p₁) := hp.trans hσt
    exact ⟨_, hx₂, hsp.setThr_right (hsp.pool.left_none ht₂')
      (hsp.tokL t (Finset.mem_union_left _ ht₂)) c₁' p₁, (proof_prod_setThr_tree ht₂').2 hside,
      Cfg.dom_setThr_tree ht₂', rfl⟩

theorem Exch.proof_merge_right {σ₁ σ₂ σ₀₂ : Cfg 𝔸 S W Fml X} (hx : Exch M sem K t σ₂ σ₀₂)
    (hsp : Split σ σ₁ σ₂) (ht₂ : t ∈ σ₂.pool.dom) (hK : K.get t ⊆ K'.get t) :
    ∃ σ₀, Exch M sem K' t σ σ₀ ∧ Split σ₀ σ₁ σ₀₂ := by
  obtain ⟨cp, hcp⟩ := FMap.mem_dom_iff.1 ht₂
  have hp : σ.pool.val t = σ₂.pool.val t := (hsp.pool.right hcp).trans hcp.symm
  rcases hx.proof_transfer hp (hsp.tok_right ht₂).symm hK with rfl | ⟨c₁, c₁', p₁, hσt, rfl, hx'⟩
  · exact ⟨σ, Exch.same, hsp⟩
  · exact ⟨_, hx', hsp.setThr_right (hsp.pool.left_none hσt)
      (hsp.tokL t (Finset.mem_union_left _ ht₂)) c₁' p₁⟩

theorem Exch.proof_supports {s : Finset 𝔸} (hx : Exch M sem K t σ σ₀)
    (hσ : Supports (↑s : Set 𝔸) σ) (hK : K.get t ⊆ s) : Supports (↑s : Set 𝔸) σ₀ := by
  cases hx with
  | same => exact hσ
  | swap ht _ _ hsafe =>
    obtain ⟨hts, -, hp⟩ := Cfg.supports_thr hσ ht
    exact Cfg.supports_setThr hσ (Finset.mem_coe.2 hts)
      (hsafe.supports.mono (Finset.coe_subset.2 hK)) (supports_iff_supp.2 hp)

omit [Infinite 𝔸] in
theorem IsThr.proof_smul (π : FinPerm 𝔸) {c : Tree (thrSigF 𝔸 Fml S).R X} (h : IsThr c) :
    IsThr (π • c) := by
  obtain ⟨k, v, κ, rfl⟩ := h
  exact ⟨k, π • v, _, Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) π (Sum.inr k) v κ⟩

omit [Infinite 𝔸] in
theorem AtThr.proof_smul (π : FinPerm 𝔸) (h : AtThr σ t) : AtThr (π • σ) (π t) := by
  obtain ⟨c, p, ht, hc⟩ := h
  exact ⟨π • c, π • p, FMap.smul_val_of_some π ht, hc.proof_smul π⟩

omit [Infinite 𝔸] in
theorem proof_atThr_smul_iff (π : FinPerm 𝔸) : AtThr (π • σ) (π t) ↔ AtThr σ t := by
  refine ⟨fun h => ?_, AtThr.proof_smul π⟩
  have h' := h.proof_smul π⁻¹
  rwa [inv_smul_smul, FinPerm.inv_apply_self] at h'

omit [Infinite 𝔸] in
theorem proof_stopPost_smul
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (σ : Cfg 𝔸 S W Fml X) (t : 𝔸) (D₁ : Finset 𝔸) (y : Part 𝔸 W Fml)
    (hy : y ∈ σ.stopPost sem t D₁) :
    π • y ∈ (π • σ).stopPost sem (π t) (D₁.map π.toEmbedding) := by
  obtain ⟨Q, hQ, hy⟩ := hy
  refine ⟨π • Q, ?_, hsem π Q y hy⟩
  rw [← Cfg.smul_tok_val, hQ]
  rfl

theorem Chain.proof_smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hSp : ∀ D₁ y, y ∈ Sp D₁ → π • y ∈ Sp' (D₁.map π.toEmbedding)) {Ks : Finset 𝔸}
    {p : Part 𝔸 W Fml} {c c' : Tree (thrSigF 𝔸 Fml S).R X} (h : Chain M sem Sp Ks p c c') :
    Chain M sem Sp' (Ks.map π.toEmbedding) (π • p) (π • c) (π • c') := by
  induction h with
  | refl => exact Chain.refl _
  | cons hl ht hs _ ih =>
    exact Chain.cons (Machine.TEqRev.smul hE hsem π (fun _ _ _ => Set.mem_univ _) hSp hl) (ht.proof_smul π)
      (supports_map_smul π hs) ih

theorem Exch.proof_smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (hx : Exch M sem K t σ σ₀) :
    Exch M sem (π • K) (π t) (π • σ) (π • σ₀) := by
  cases hx with
  | same => exact Exch.same
  | @swap c c' p ht hthr hch hsafe =>
    rw [Cfg.smul_setThr]
    refine Exch.swap (c := π • c) (FMap.smul_val_of_some π ht) (hthr.proof_smul π) ?_ ?_
    · rw [KMap.smul_get]
      exact hch.proof_smul hE hsem π (proof_stopPost_smul hsem π σ t)
    · rw [KMap.smul_get]
      exact Machine.SafeDRev.smul hE hsem π (fun _ _ _ => Set.mem_univ _) (proof_stopPost_smul hsem π σ t) hsafe

end Exchange

omit [Nominal 𝔸 X] in
theorem BStep.proof_mem_pool {σ₂ σ₂' : Cfg 𝔸 S W Fml X} {t : 𝔸} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml X} (h : BStep M sem σ₂ t B N l σ₂') : t ∈ σ₂.pool.dom := by
  cases h <;> exact FMap.mem_dom_of_eq_some (by assumption)

section Named

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

theorem proof_sloppy_supports_iff {s : Set 𝔸} {x : (E.sloppy M sem F).Q} :
    Supports s x ↔ Supports s x.2.1 ∧
      Supports s (x.2.2 : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q) :=
  ghost_supports_iff (E := E.beside M sem F)

theorem Env.Named.proof_sloppy (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {G : Finset 𝔸} (hN : E.Named G)
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q)) :
    (E.sloppy M sem F).Named G where
  part π hπ x := rfl
  move π hπ x B N l acc x' hm := by
    have hm' : SlMove M sem E F x B N l acc x' := hm
    cases hm' with
    | @thr σ₂ σ₀ σ₂' g₁ g₁' q b b' K t B N l acc hx hbs hprod hbud hacc =>
      show SlMove M sem E F (b, π • K, π • σ₂, π • g₁, π • q) _ _ _ acc
        (b', π • K.add t B, π • σ₂', π • g₁', π • q)
      rw [KMap.smul_add]
      refine SlMove.thr (hx.proof_smul hE hsem π) (hbs.smul hE hsem π) ?_
        (hbud.congr (cost' := AtThr (π • σ₂) (π t) ∧ ¬ F (π • q)) ?_)
        (fun h => hF π hπ _ (hacc h))
      · rw [hN.part π hπ, Cfg.slots_smul]
        exact Cfg.prod_smul π hprod
      · refine and_congr (proof_atThr_smul_iff π).symm (not_congr ⟨hF π hπ q, fun hq => ?_⟩)
        have := hF π⁻¹ (fun a ha => FinPerm.inv_apply_of_fixes (hπ a ha)) _ hq
        rwa [inv_smul_smul] at this
    | @bot σ₂ g₁ q b K t p acc ht hacc =>
      show SlMove M sem E F (b, π • K, π • σ₂, π • g₁, π • q) _ _ _ acc
        (b, π • K, π • σ₂, π • g₁, π • q)
      rw [Finset.map_empty, MvLbl.smul_quiet]
      refine SlMove.bot (t := π t) (p := π • p) ?_ (fun h => hF π hπ _ (hacc h))
      have h1 := FMap.smul_val_of_some π ht
      rw [show π • ((⊥ : Tree (thrSigF 𝔸 Fml S).R X), p) = (⊥, π • p) from by
        rw [Prod.smul_mk, Tree.smul_bot]] at h1
      exact h1
    | @env x x' b K B N l acc hm' =>
      exact SlMove.env (b := b) (K := π • K) (hm'.smul hsem hN hπ)
  known x B N l acc x' hm := by
    have hm' : SlMove M sem E F x B N l acc x' := hm
    cases hm' with
    | thr _ hbs _ _ _ => exact hbs.made_subset hW
    | bot _ _ => exact Finset.Subset.refl _
    | env hm' => exact hm'.known hN
  made s x B N l acc x' hGs hx hm := by
    have hm' : SlMove M sem E F x B N l acc x' := hm
    obtain ⟨hK, hx₂⟩ := proof_sloppy_supports_iff.1 hx
    have hss : s ⊆ s ∪ B ∪ l.given := Finset.subset_union_left.trans Finset.subset_union_left
    cases hm' with
    | @thr σ₂ σ₀ σ₂' g₁ g₁' q b b' K t B N l acc hex hbs hprod hbud hacc =>
      have hσ : Supports (↑s : Set 𝔸) σ₂ := fun π hπ => congrArg Prod.fst (hx₂ π hπ)
      have hσ₀ : Supports (↑s : Set 𝔸) σ₀ := hex.proof_supports hσ (KMap.get_subset hK t)
      have hx₀ : Supports (↑s : Set 𝔸) (σ₀, g₁, q) := fun π hπ => by
        have h2 : π • (g₁, q) = (g₁, q) := congrArg Prod.snd (hx₂ π hπ)
        rw [Prod.smul_mk, hσ₀ π hπ, h2]
      obtain ⟨h1, h2⟩ := (BsThr.mk (g₁ := g₁) hbs hprod).made hW hM hI hN hGs hx₀
      obtain ⟨cp, hcp⟩ := FMap.mem_dom_iff.1 hbs.proof_mem_pool
      have hts : t ∈ s := (Cfg.supports_thr (c := cp.1) (p := cp.2) hσ₀ hcp).1
      refine ⟨proof_sloppy_supports_iff.2 ⟨KMap.supports_add (hK.mono (Finset.coe_subset.2 hss))
        (hss hts) (Finset.subset_union_right.trans Finset.subset_union_left), h1⟩, h2⟩
    | @bot σ₂ g₁ q b K t p acc ht hacc =>
      exact ⟨hx.mono (Finset.coe_subset.2 hss), MvLbl.supports_iff.2 (Finset.empty_subset _)⟩
    | @env x x' b K B N l acc hm' =>
      obtain ⟨h1, h2⟩ := hm'.made hN hGs hx₂
      exact ⟨proof_sloppy_supports_iff.2 ⟨hK.mono (Finset.coe_subset.2 hss), h1⟩, h2⟩
  fresh x B N l acc x' hm := by
    have hm' : SlMove M sem E F x B N l acc x' := hm
    cases hm' with
    | thr _ hbs _ _ _ => exact BStep.fresh hbs
    | bot _ _ => exact Finset.empty_subset _
    | env hm' => exact hm'.fresh hN

end Named

end Pool

end SSA
