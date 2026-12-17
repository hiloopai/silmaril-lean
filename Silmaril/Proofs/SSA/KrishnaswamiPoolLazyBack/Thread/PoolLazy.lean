module

public import Silmaril.SSA.KrishnaswamiPoolLazyBack.Thread.PoolLazy.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazy.lean
   Revision 2a3fbcd13e38ad185ed8acbcb285670799c42afa. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V2a3fbcd1.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

theorem LzSt.proof_supports_iff {Q : Type u} [MulAction (FinPerm 𝔸) Q] {s : Finset 𝔸}
    {x : LzSt 𝔸 S W Fml Y Q} :
    Supports (↑s : Set 𝔸) x ↔ Supports (↑s : Set 𝔸) x.pool ∧ Supports (↑s : Set 𝔸) x.prod ∧
      Supports (↑s : Set 𝔸) x.env ∧ x.wait ⊆ s ∧ x.priv ⊆ s ∧
      (∀ b ∈ x.bound, b.1 ∈ s ∧ b.2 ∈ s) ∧ x.seen ⊆ s ∧ Supports (↑s : Set 𝔸) x.park := by
  have key : ∀ P : Finset 𝔸, (∀ π : FinPerm 𝔸, (∀ a ∈ (↑s : Set 𝔸), π a = a) →
      P.map π.toEmbedding = P) → P ⊆ s := by
    intro P hP a ha
    by_contra has
    obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (P ∪ s ∪ {a})
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hb
    obtain ⟨⟨hbP, hbs⟩, hba⟩ := hb
    have h1 := hP (FinPerm.swap a b) fun c hc => FinPerm.swap_apply_of_ne_of_ne
      (fun e => has (e ▸ hc)) (fun e => hbs (e ▸ hc))
    have h2 : FinPerm.swap a b a ∈ P.map (FinPerm.swap a b).toEmbedding :=
      Finset.mem_map_of_mem _ ha
    rw [h1, FinPerm.swap_apply_left] at h2
    exact hbP h2
  have keyL : ∀ L : List (𝔸 × 𝔸), (∀ π : FinPerm 𝔸, (∀ a ∈ (↑s : Set 𝔸), π a = a) →
      L.map (fun b => (π b.1, π b.2)) = L) → ∀ b ∈ L, b.1 ∈ s ∧ b.2 ∈ s := by
    intro L hL b hb
    have e1 : ∀ (f : 𝔸 × 𝔸 → 𝔸), (f = Prod.fst ∨ f = Prod.snd) →
        ((L.map f).toFinset ⊆ s) := by
      intro f hf
      refine key _ fun π hπ => ?_
      rw [Finset.map_eq_image]
      show Finset.image _ (Multiset.toFinset (↑(L.map f) : Multiset 𝔸)) = _
      rw [Finset.image_toFinset, Multiset.map_coe, List.map_map]
      conv_rhs => rw [← hL π hπ, List.map_map]
      rcases hf with rfl | rfl <;> rfl
    exact ⟨e1 Prod.fst (Or.inl rfl) (List.mem_toFinset.2 (List.mem_map_of_mem hb)),
      e1 Prod.snd (Or.inr rfl) (List.mem_toFinset.2 (List.mem_map_of_mem hb))⟩
  constructor
  · intro hx
    exact ⟨fun π hπ => congrArg LzSt.pool (hx π hπ), fun π hπ => congrArg LzSt.prod (hx π hπ),
      fun π hπ => congrArg LzSt.env (hx π hπ),
      key _ fun π hπ => congrArg LzSt.wait (hx π hπ),
      key _ fun π hπ => congrArg LzSt.priv (hx π hπ),
      keyL _ fun π hπ => congrArg LzSt.bound (hx π hπ),
      key _ fun π hπ => congrArg LzSt.seen (hx π hπ), fun π hπ => congrArg LzSt.park (hx π hπ)⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ π hπ
    obtain ⟨σ, g, q, V, P, bd, sn, k⟩ := x
    rw [LzSt.smul_def]
    simp only at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
    rw [h1 π hπ, h2 π hπ, h3 π hπ, h8 π hπ, FinPerm.map_eq_of_fixes fun a ha => hπ a (h4 ha),
      FinPerm.map_eq_of_fixes fun a ha => hπ a (h5 ha),
      FinPerm.map_eq_of_fixes fun a ha => hπ a (h7 ha)]
    congr 1
    conv_rhs => rw [← List.map_id bd]
    refine List.map_congr_left fun b hb => ?_
    rw [hπ _ (h6 b hb).1, hπ _ (h6 b hb).2]
    rfl

theorem LzSt.proof_seen_subset {Q : Type u} [MulAction (FinPerm 𝔸) Q] {s : Finset 𝔸}
    {x : LzSt 𝔸 S W Fml Y Q} (h : Supports (↑s : Set 𝔸) x) : x.seen ⊆ s :=
  (LzSt.proof_supports_iff.1 h).2.2.2.2.2.2.1

omit [Infinite 𝔸] in
theorem LzSt.proof_shown_smul {Q : Type u} [MulAction (FinPerm 𝔸) Q] (π : FinPerm 𝔸)
    (x : LzSt 𝔸 S W Fml Y Q) : (π • x).shown = π • x.shown := by
  rw [LzSt.shown, LzSt.shown, markHeld_smul, stripTok_smul, Finset.map_sdiff]
  rfl

variable {M : Machine 𝔸 S W}

theorem LzBd.proof_one_not_seen {Q : Type u} [MulAction (FinPerm 𝔸) Q] {x : LzSt 𝔸 S W Fml Y Q} {u : 𝔸}
    (h : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x ∧ u ∉ s₀) : u ∉ x.seen := by
  obtain ⟨s₀, hs₀, hu⟩ := h
  exact fun h' => hu (LzSt.proof_seen_subset hs₀ h')

section Lazy

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {hid : E.Q → Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}

omit [Infinite 𝔸] in
theorem LzSt.proof_bind_smul (π : FinPerm 𝔸) (w u : 𝔸) (x : LzSt 𝔸 S W Fml Y E.Q) :
    π • x.bind w u = (π • x).bind (π w) (π u) := by
  have hc := SSA.SC.Pool.FinPerm.mul_swap_conj π w u
  have hm : ∀ B : Finset 𝔸, (B.map (FinPerm.swap w u).toEmbedding).map π.toEmbedding =
      (B.map π.toEmbedding).map (FinPerm.swap (π w) (π u)).toEmbedding := fun B => by
    rw [← SSA.SC.Pool.FinPerm.map_mul_lib, ← SSA.SC.Pool.FinPerm.map_mul_lib, hc]
  rw [LzSt.smul_def, LzSt.smul_def]
  simp only [LzSt.bind]
  simp only [← mul_smul, hc, Finset.map_erase, hm, List.map_cons, List.map_map]
  congr 2
  refine List.map_congr_left fun b _ => ?_
  simp only [Function.comp_apply, SSA.SC.Pool.FinPerm.apply_swap]

omit [Infinite 𝔸] in
theorem LzSt.proof_bind_wait {w u : 𝔸} {x : LzSt 𝔸 S W Fml Y E.Q} (hw : w ∈ x.wait)
    (hu : u ∉ x.wait) : (x.bind w u).wait = x.wait.erase w := by
  ext a
  show a ∈ (x.wait.map (FinPerm.swap w u).toEmbedding).erase u ↔ a ∈ x.wait.erase w
  rw [Finset.mem_erase, Finset.mem_erase, FinPerm.mem_map, FinPerm.swap_inv]
  by_cases hau : a = u
  · subst hau
    simp [hu]
  · by_cases haw : a = w
    · subst haw
      simp [hu]
    · rw [FinPerm.swap_apply_of_ne_of_ne haw hau]
      tauto

omit [Infinite 𝔸] in
theorem LzSt.proof_bind_wait_subset {w u : 𝔸} {x : LzSt 𝔸 S W Fml Y E.Q} (hw : w ∈ x.wait) :
    (x.bind w u).wait ⊆ x.wait := by
  intro a ha
  have ha' : a ∈ (x.wait.map (FinPerm.swap w u).toEmbedding).erase u := ha
  rw [Finset.mem_erase, FinPerm.mem_map, FinPerm.swap_inv] at ha'
  obtain ⟨hau, ha'⟩ := ha'
  by_cases haw : a = w
  · exact haw ▸ hw
  · rwa [FinPerm.swap_apply_of_ne_of_ne haw hau] at ha'

theorem LzSt.proof_supports_bind {s : Finset 𝔸} {w u : 𝔸} {x : LzSt 𝔸 S W Fml Y E.Q}
    (hx : Supports (↑s : Set 𝔸) x) (hw : w ∈ s) (hu : u ∈ s) :
    Supports (↑s : Set 𝔸) (x.bind w u) := by
  have hs : s.map (FinPerm.swap w u).toEmbedding = s := by
    ext a
    rw [FinPerm.mem_map, FinPerm.swap_inv]
    by_cases haw : a = w
    · subst haw
      rw [FinPerm.swap_apply_left]
      exact ⟨fun _ => hw, fun _ => hu⟩
    · by_cases hau : a = u
      · subst hau
        rw [FinPerm.swap_apply_right]
        exact ⟨fun _ => hu, fun _ => hw⟩
      · rw [FinPerm.swap_apply_of_ne_of_ne haw hau]
  have h := supports_map_smul (FinPerm.swap w u) hx
  rw [hs] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := LzSt.proof_supports_iff.1 h
  refine LzSt.proof_supports_iff.2 ⟨h1, h2, h3, (Finset.erase_subset _ _).trans h4, h5, ?_, h7⟩
  intro b hb
  rcases List.mem_cons.1 hb with rfl | hb
  · exact ⟨hw, hu⟩
  · exact h6 b hb

theorem LzBd.proof_smul (π : FinPerm 𝔸) {x y : LzSt 𝔸 S W Fml Y E.Q} {l : MvLbl 𝔸 W Fml Z}
    (h : LzBd x l y) : LzBd (π • x) (π • l) (π • y) := by
  induction h with
  | @one l w u hw hu hs hd =>
    obtain ⟨s₀, hs₀, hus⟩ := hs
    rw [LzSt.proof_bind_smul]
    refine LzBd.one (Finset.mem_map_of_mem π.toEmbedding hw)
      (by rw [MvLbl.given_smul]; exact Finset.mem_map_of_mem π.toEmbedding hu)
      ⟨s₀.map π.toEmbedding, supports_map_smul π hs₀, ?_⟩ ?_
    · rw [FinPerm.mem_map, FinPerm.inv_apply_self]
      exact hus
    · rw [MvLbl.names_smul]
      exact (Finset.disjoint_map _).2 hd
  | @more y l w u _ hw hu hs ih =>
    obtain ⟨s₀, hs₀, hus⟩ := hs
    rw [LzSt.proof_bind_smul]
    refine LzBd.more ih (Finset.mem_map_of_mem π.toEmbedding hw)
      (by rw [MvLbl.given_smul]; exact Finset.mem_map_of_mem π.toEmbedding hu)
      ⟨s₀.map π.toEmbedding, supports_map_smul π hs₀, ?_⟩
    rw [FinPerm.mem_map, FinPerm.inv_apply_self]
    exact hus

theorem LzBd.proof_made {x y : LzSt 𝔸 S W Fml Y E.Q} {l : MvLbl 𝔸 W Fml Z} (h : LzBd x l y) :
    l ≠ .quiet ∧ ∀ s : Finset 𝔸, Supports (↑s : Set 𝔸) x →
      Supports (↑(s ∪ l.given) : Set 𝔸) y := by
  induction h with
  | @one l w u hw hu _ _ =>
    refine ⟨by rintro rfl; exact Finset.notMem_empty _ hu, fun s hx => ?_⟩
    have hw' : w ∈ s := (LzSt.proof_supports_iff.1 hx).2.2.2.1 hw
    exact LzSt.proof_supports_bind (hx.mono (Finset.coe_subset.2 Finset.subset_union_left))
      (Finset.mem_union_left _ hw') (Finset.mem_union_right _ hu)
  | @more y l w u _ hw hu _ ih =>
    obtain ⟨hl, hy⟩ := ih
    refine ⟨hl, fun s hx => ?_⟩
    have hy' := hy s hx
    exact LzSt.proof_supports_bind hy' ((LzSt.proof_supports_iff.1 hy').2.2.2.1 hw)
      (Finset.mem_union_right _ hu)

theorem LzBd.proof_conf {x y : LzSt 𝔸 S W Fml Y E.Q} {l : MvLbl 𝔸 W Fml Z} (h : LzBd x l y) :
    Disjoint l.names x.wait ∧ y.wait ⊆ x.wait := by
  induction h with
  | one hw _ _ hd => exact ⟨hd, LzSt.proof_bind_wait_subset hw⟩
  | more _ hw _ _ ih => exact ⟨ih.1, (LzSt.proof_bind_wait_subset hw).trans ih.2⟩

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem OwnKind.proof_smul (π : FinPerm 𝔸) {σ₂ : Cfg 𝔸 S W Fml Y} {P : Finset 𝔸} {s : 𝔸}
    {T₁ : Tbl 𝔸 W Fml} {k₀ : Part 𝔸 W Fml} (h : OwnKind σ₂ P s T₁ k₀) :
    OwnKind (π • σ₂) (P.map π.toEmbedding) (π s) (π • T₁) (π • k₀) := by
  have hP : ∀ a, a ∉ P → π a ∉ P.map π.toEmbedding := fun a ha => by
    rw [FinPerm.mem_map, FinPerm.inv_apply_self]
    exact ha
  cases h with
  | plain =>
    rw [NomSepAlg.smul_emp]
    exact OwnKind.plain
  | @deferRel ℓ R κ p hn hℓ hs =>
    rw [Tbl.smul_lkIns, NomSepAlg.smul_emp]
    exact OwnKind.deferRel (R := π • R) (FMap.smul_val_of_none π hn) (hP ℓ hℓ)
      (Cfg.pool_smul_node π hs)
  | @deferStop Q κ p hn hs hpool htok =>
    rw [Tbl.smul_thIns, smul_runTok]
    exact OwnKind.deferStop (Q := π • Q) (FMap.smul_val_of_none π hn) (hP s hs)
      (Cfg.pool_smul_node π hpool) (FMap.smul_val_of_some π htok)
  | @destroy ℓ R r κ p hlk hℓ hs =>
    rw [smul_cell]
    exact OwnKind.destroy (R := π • R) (r := π • r) (FMap.smul_val_of_some π hlk) (hP ℓ hℓ)
      (Cfg.pool_smul_node π hs)
  | @join a Q pq κ p hth ha hs =>
    rw [smul_hdl]
    exact OwnKind.join (pq := π • pq) (FMap.smul_val_of_some π hth) (hP a ha)
      (Cfg.pool_smul_node π hs)
  | @detach a Q e κ p hth ha hs =>
    rw [smul_hdl]
    exact OwnKind.detach (e := π • e) (FMap.smul_val_of_some π hth) (hP a ha)
      (Cfg.pool_smul_node π hs)

theorem LzThr.proof_smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hRs : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z r u, Rs z r u → Rs (π • z) (π • r) (π • u))
    (hN : E.Named G) {π : FinPerm 𝔸} (hπ : ∀ a ∈ G, π a = a)
    {x x' : LzSt 𝔸 S W Fml Y E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    (h : LzThr M sem E G Rs x B N l x') :
    LzThr M sem E G Rs (π • x) (B.map π.toEmbedding) (N.map π.toEmbedding) (π • l) (π • x') := by
  cases h with
  | @out σ₂ σ₂' g₁ g₁' k q s B N V P sn bd l l₀ hl hbs hmade hrel hprod =>
    rw [LzSt.smul_def, LzSt.smul_def]
    simp only
    rw [Finset.map_union, Finset.map_union, ← MvLbl.names_smul]
    refine LzThr.out (hl.smul_noRes π) (hbs.smul hE hsem π)
      (by rw [MvLbl.made_smul, hmade, Finset.map_empty]) ?_ ?_
    · intro ℓ r he
      have he' : l₀ = .node (.release (π⁻¹ ℓ) (π⁻¹ • r)) := by
        have h1 := congrArg (π⁻¹ • ·) he
        simp only [inv_smul_smul, MvLbl.smul_node, Lbl.smul_release] at h1
        exact h1
      have h2 := FMap.smul_val_of_none π (hrel _ _ he')
      rw [FinPerm.apply_inv_self] at h2
      exact h2
    · rw [hN.part π hπ, Cfg.slots_smul]
      exact Cfg.prod_smul π hprod
  | @own σ₂ σ₂' T₁ k₀ k k' r' g₁ g₁' q s B N V P sn bd hpe hst hna hj hjk hprod hsh hsup =>
    have e1 : (⟨(π • σ₂').setRest (π • r'), π • g₁', π • q, V.map π.toEmbedding,
        P.map π.toEmbedding ∪ B.map π.toEmbedding, bd.map fun b => (π b.1, π b.2),
        sn.map π.toEmbedding ∪ B.map π.toEmbedding, π • k'⟩ :
          LzSt 𝔸 S W Fml Y E.Q) = π • ⟨σ₂'.setRest r', g₁', q, V, P ∪ B, bd, sn ∪ B, k'⟩ := by
      rw [LzSt.smul_def, Finset.map_union, Finset.map_union, Cfg.smul_setRest]
    have e2 : (⟨π • σ₂, π • g₁, π • q, V.map π.toEmbedding, P.map π.toEmbedding,
        bd.map fun b => (π b.1, π b.2), sn.map π.toEmbedding, π • k⟩ : LzSt 𝔸 S W Fml Y E.Q) =
          π • ⟨σ₂, g₁, q, V, P, bd, sn, k⟩ := rfl
    rw [LzSt.smul_def, LzSt.smul_def, MvLbl.smul_quiet, Cfg.smul_setRest]
    simp only
    rw [Finset.map_union, Finset.map_union]
    refine LzThr.own (T₁ := π • T₁) (k₀ := π • k₀) (s := π s) (hpe.proof_smul π) ?_ ?_
      (NomSepAlg.join_smul π hj) (NomSepAlg.join_smul π hjk) ?_ ?_ ?_
    · rw [hN.part π hπ]
      exact hst.smul hE hsem π
    · intro k v κ p hp
      have h1 := Cfg.pool_smul_node (S := S) (X := Y) π⁻¹ (k := Sum.inl k) hp
      rw [inv_smul_smul, FinPerm.inv_apply_self] at h1
      exact hna k _ _ _ h1
    · rw [hN.part π hπ, ← Cfg.smul_setRest, Cfg.slots_smul]
      exact Cfg.prod_smul π hprod
    · rw [e1, e2, LzSt.proof_shown_smul, LzSt.proof_shown_smul, Prod.smul_snd, Prod.smul_snd, hsh]
    · intro s₁ h1
      have h2 := supports_map_smul π⁻¹ h1
      rw [inv_smul_smul] at h2
      obtain ⟨hT, hk⟩ := hsup _ h2
      have hT' := supports_map_smul π hT
      rw [FinPerm.map_inv_map] at hT'
      refine ⟨hT', ?_⟩
      rw [← map_supp]
      refine (Finset.map_subset_map.2 hk).trans ?_
      rw [FinPerm.map_inv_map]
  | @resume σ₂ g₁ g₁' k q s z r o u B V P sn bd hsp hso hu hsupp hprod =>
    rw [LzSt.smul_def, LzSt.smul_def, Finset.map_union, Finset.map_union, ← MvLbl.names_smul,
      MvLbl.smul_cont, Cfg.smul_putTok, Cfg.smul_setThr]
    simp only
    rw [Finset.map_union]
    refine LzThr.resume (fun h => hsp (FMap.mem_smul_dom.1 h))
      (fun h => hso (FMap.mem_smul_dom.1 h)) (hRs π hπ z r u hu) ?_ ?_
    · intro s₁ hG h1
      have h2 := supports_map_smul π⁻¹
        (show Supports (↑s₁ : Set 𝔸) (π • (⟨σ₂, g₁, q, V, P, bd, sn, k⟩ : LzSt 𝔸 S W Fml Y E.Q))
          from h1)
      rw [inv_smul_smul] at h2
      have hG' : G ⊆ s₁.map π⁻¹.toEmbedding :=
        FinPerm.subset_map_of_fixes (fun a ha => FinPerm.inv_apply_of_fixes (hπ a ha)) hG
      have h3 := supports_map_smul π (hsupp _ hG' h2)
      rw [Finset.map_union, Finset.map_union, FinPerm.map_inv_map, ← MvLbl.given_smul] at h3
      exact h3
    · have h2 := Cfg.prod_smul π hprod
      rw [← Cfg.slots_smul, Cfg.smul_putTok, Cfg.smul_setThr, ← hN.part π hπ] at h2
      exact h2

theorem LzThr.proof_known (hW : NomSepAlg.W1 𝔸 W) {x x' : LzSt 𝔸 S W Fml Y E.Q} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml Z} (h : LzThr M sem E G Rs x B N l x') : B ⊆ N := by
  cases h with
  | out _ hbs _ _ _ => exact hbs.made_subset hW
  | own _ hst _ _ _ _ _ _ => exact hst.made_subset
  | resume _ _ _ _ _ => exact Finset.Subset.refl _

theorem LzThr.proof_made_eq {x x' : LzSt 𝔸 S W Fml Y E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    (h : LzThr M sem E G Rs x B N l x') : l.made = ∅ := by
  cases h with
  | out hl _ hmade _ _ => rw [hl.made_noRes, hmade]
  | own _ _ _ _ _ _ _ _ => rfl
  | resume _ _ _ _ _ => rfl

theorem LzThr.proof_grow {x x' : LzSt 𝔸 S W Fml Y E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    (h : LzThr M sem E G Rs x B N l x') : x'.wait ⊆ x.wait ∪ B := by
  cases h with
  | out _ _ _ _ _ => exact Finset.subset_union_left
  | own _ _ _ _ _ _ _ _ => exact Finset.subset_union_left
  | resume _ _ _ _ _ => exact Finset.Subset.refl _

theorem LzThr.proof_made (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hI : M.NoInvent)
    (hN : E.Named G) {s : Finset 𝔸} (hGs : G ⊆ s)
    {x x' : LzSt 𝔸 S W Fml Y E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    (hx : Supports (↑s : Set 𝔸) x) (h : LzThr M sem E G Rs x B N l x') :
    Supports (↑(s ∪ B ∪ l.given) : Set 𝔸) x' ∧ Supports (↑(s ∪ B ∪ l.given) : Set 𝔸) l := by
  have hW' := part_W1 (Fml := Fml) hW
  obtain ⟨hσ, -, hq, hV, hP, hbd, hsn, hk⟩ := LzSt.proof_supports_iff.1 hx
  cases h with
  | @out σ₂ σ₂' g₁ g₁' k q t B N V P sn bd l l₀ hl hbs _ _ hprod =>
    simp only at hσ hq hV hP hbd hsn hk
    obtain ⟨e1, e2⟩ := hl.names_noRes
    rw [e1]
    have hss : s ⊆ s ∪ B ∪ l₀.given := Finset.subset_union_left.trans Finset.subset_union_left
    have hB : B ⊆ s ∪ B ∪ l₀.given := Finset.subset_union_right.trans Finset.subset_union_left
    obtain ⟨h1, h2⟩ := hbs.supports hW hM hI hσ
    have hlab : l.names ⊆ s ∪ B ∪ l₀.given := by
      rw [e2]
      exact MvLbl.supports_iff.1 h2
    have hq' := hq.mono (Finset.coe_subset.2 hss)
    refine ⟨LzSt.proof_supports_iff.2 ⟨h1, Cfg.supports_prod h1
      (supports_iff_supp.2 (hN.supp_part (hGs.trans hss) hq')) hprod, hq', hV.trans hss,
      hP.trans hss, fun b hb => ⟨hss (hbd b hb).1, hss (hbd b hb).2⟩,
      Finset.union_subset (Finset.union_subset (hsn.trans hss) hB) hlab,
      hk.mono (Finset.coe_subset.2 hss)⟩, ?_⟩
    exact MvLbl.supports_iff.2 hlab
  | @own σ₂ σ₂' T₁ k₀ k k' r' g₁ g₁' q t B N V P sn bd _ hst hna hj hjk hprod _ hsup =>
    simp only at hσ hq hV hP hbd hsn hk
    have hss : s ⊆ s ∪ B ∪ (MvLbl.quiet : MvLbl 𝔸 W Fml Z).given :=
      Finset.subset_union_left.trans Finset.subset_union_left
    have hsub : s ∪ B ⊆ s ∪ B ∪ (MvLbl.quiet : MvLbl 𝔸 W Fml Z).given := Finset.subset_union_left
    obtain ⟨hT, hk₀⟩ := hsup s hσ
    have h1 := hst.supports_made hW hI hM (Cfg.supports_withTbl hσ hT)
      fun k v κ p hp => absurd hp (hna k v κ p)
    have hr' : Supports (↑(s ∪ B) : Set 𝔸) r' := by
      refine supports_iff_supp.2 ?_
      rw [hW' _ _ _ hj]
      exact Finset.union_subset (Cfg.supp_rest h1) (hk₀.trans Finset.subset_union_left)
    have hk' : Supports (↑(s ∪ B ∪ (MvLbl.quiet : MvLbl 𝔸 W Fml Z).given) : Set 𝔸) k' := by
      refine supports_iff_supp.2 ?_
      rw [hW' _ _ _ hjk]
      exact Finset.union_subset (supp_subset hk |>.trans hss) (hk₀.trans hss)
    have h1' := (Cfg.supports_setRest h1 hr').mono (Finset.coe_subset.2 hsub)
    have hq' := hq.mono (Finset.coe_subset.2 hss)
    refine ⟨LzSt.proof_supports_iff.2 ⟨h1', Cfg.supports_prod h1'
      (supports_iff_supp.2 (hN.supp_part (hGs.trans hss) hq')) hprod, hq', hV.trans hss,
      Finset.union_subset (hP.trans hss) (Finset.subset_union_right.trans hsub),
      fun b hb => ⟨hss (hbd b hb).1, hss (hbd b hb).2⟩,
      Finset.union_subset (hsn.trans hss) (Finset.subset_union_right.trans hsub), hk'⟩,
      MvLbl.supports_iff.2 (Finset.empty_subset _)⟩
  | @resume σ₂ g₁ g₁' k q t z r o u B V P sn bd hsp hso hu hsupp hprod =>
    simp only at hσ hq hV hP hbd hsn hk
    have hss : s ⊆ s ∪ B ∪ (MvLbl.cont t z r o : MvLbl 𝔸 W Fml Z).given :=
      Finset.subset_union_left.trans Finset.subset_union_left
    have hB : B ⊆ s ∪ B ∪ (MvLbl.cont t z r o : MvLbl 𝔸 W Fml Z).given :=
      Finset.subset_union_right.trans Finset.subset_union_left
    have hgv : (MvLbl.cont t z r o : MvLbl 𝔸 W Fml Z).given
        ⊆ s ∪ B ∪ (MvLbl.cont t z r o : MvLbl 𝔸 W Fml Z).given := Finset.subset_union_right
    have ht : t ∈ s ∪ B ∪ (MvLbl.cont t z r o : MvLbl 𝔸 W Fml Z).given :=
      hgv (Finset.mem_union_left _ (Finset.mem_singleton_self t))
    have hr : supp r ⊆ s ∪ B ∪ (MvLbl.cont t z r o : MvLbl 𝔸 W Fml Z).given := fun a ha =>
      hgv (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ ha)))
    have ho : supp o ⊆ s ∪ B ∪ (MvLbl.cont t z r o : MvLbl 𝔸 W Fml Z).given := fun a ha =>
      hgv (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ ha)))
    have hlab : Supports (↑(s ∪ B ∪ (MvLbl.cont t z r o : MvLbl 𝔸 W Fml Z).given) : Set 𝔸)
        (MvLbl.cont t z r o : MvLbl 𝔸 W Fml Z) := MvLbl.supports_iff.2 hgv
    have hdz := hsupp s hGs hx
    have hq' := hq.mono (Finset.coe_subset.2 hss)
    have h1 := Cfg.supports_putTok (Cfg.supports_setThr (hσ.mono (Finset.coe_subset.2 hss))
      (Finset.mem_coe.2 ht) hdz (supports_iff_supp.2 hr)) (Finset.mem_coe.2 ht)
      (supports_iff_supp.2 ho)
    refine ⟨LzSt.proof_supports_iff.2 ⟨h1, Cfg.supports_prod h1
      (supports_iff_supp.2 (hN.supp_part (hGs.trans hss) hq')) hprod, hq',
      Finset.union_subset (hV.trans hss) hB,
      hP.trans hss, fun b hb => ⟨hss (hbd b hb).1, hss (hbd b hb).2⟩,
      Finset.union_subset (Finset.union_subset (hsn.trans hss) hB)
        (MvLbl.supports_iff.1 hlab), hk.mono (Finset.coe_subset.2 hss)⟩, hlab⟩

theorem LzPub.proof_smul (hN : E.Named G) {π : FinPerm 𝔸} (hπ : ∀ a ∈ G, π a = a)
    {x x' : LzSt 𝔸 S W Fml Y E.Q} {l : MvLbl 𝔸 W Fml Z} (h : LzPub sem E x l x') :
    LzPub sem E (π • x) (π • l) (π • x') := by
  cases h with
  | @rel σ₂ g₁ g₁' k q ℓ R r V P sn bd hlk hℓ hprod =>
    rw [LzSt.smul_def, LzSt.smul_def, Finset.map_union, ← MvLbl.names_smul, MvLbl.smul_node,
      Cfg.smul_withTbl, Tbl.smul_lkDel]
    refine LzPub.rel (R := π • R) (FMap.smul_val_of_some π hlk) ?_ ?_
    · rw [FinPerm.mem_map, FinPerm.inv_apply_self]
      exact hℓ
    · have h2 := Cfg.prod_smul π hprod
      rw [← Cfg.slots_smul, Cfg.smul_withTbl, Tbl.smul_lkDel, ← hN.part π hπ] at h2
      exact h2
  | @stop σ₂ g₁ g₁' k k₁ q a Q p r₁ V P sn bd hth ha hsp hj hjk hprod =>
    rw [LzSt.smul_def, LzSt.smul_def, Finset.map_union, ← MvLbl.names_smul, MvLbl.smul_node,
      Cfg.smul_setRest, Cfg.smul_withTbl, Tbl.smul_thDel]
    refine LzPub.stop (Q := π • Q) (FMap.smul_val_of_some π hth) ?_ ?_ ?_ ?_ ?_
    · rw [FinPerm.mem_map, FinPerm.inv_apply_self]
      exact ha
    · rw [← stripTok_smul, hsp]
    · have h2 := NomSepAlg.join_smul π hj
      rw [smul_runTok] at h2
      exact h2
    · have h2 := NomSepAlg.join_smul π hjk
      rw [smul_runTok] at h2
      exact h2
    · have h2 := Cfg.prod_smul π hprod
      rw [← Cfg.slots_smul, Cfg.smul_setRest, Cfg.smul_withTbl, Tbl.smul_thDel,
        ← hN.part π hπ] at h2
      exact h2

theorem LzPub.proof_made (hW : NomSepAlg.W1 𝔸 W) (hN : E.Named G) {s : Finset 𝔸} (hGs : G ⊆ s)
    {x x' : LzSt 𝔸 S W Fml Y E.Q} {l : MvLbl 𝔸 W Fml Z}
    (hx : Supports (↑s : Set 𝔸) x) (h : LzPub sem E x l x') :
    Supports (↑s : Set 𝔸) x' ∧ Supports (↑s : Set 𝔸) l := by
  have hW' := part_W1 (Fml := Fml) hW
  obtain ⟨hσ, -, hq, hV, hP, hbd, hsn, hk⟩ := LzSt.proof_supports_iff.1 hx
  cases h with
  | @rel σ₂ g₁ g₁' k q ℓ R r V P sn bd hlk hℓ hprod =>
    simp only at hσ hq hV hP hbd hsn hk
    obtain ⟨hℓs, -, hfr⟩ := Tbl.supports_lk (Cfg.supports_tbl hσ) hlk
    have h1 := Cfg.supports_withTbl hσ (Tbl.supports_lkDel (Cfg.supports_tbl hσ) hℓs)
    have hlab : Supports (↑s : Set 𝔸) (MvLbl.node (.release ℓ r) : MvLbl 𝔸 W Fml Z) :=
      MvLbl.supports_iff.2
        (Finset.union_subset (Finset.singleton_subset_iff.2 hℓs) (LockE.supp_of_free hfr))
    exact ⟨LzSt.proof_supports_iff.2 ⟨h1, Cfg.supports_prod h1
      (supports_iff_supp.2 (hN.supp_part hGs hq)) hprod, hq, hV, hP, hbd,
      Finset.union_subset hsn (MvLbl.supports_iff.1 hlab), hk⟩, hlab⟩
  | @stop σ₂ g₁ g₁' k k₁ q a Q p r₁ V P sn bd hth ha _ hj hjk hprod =>
    simp only at hσ hq hV hP hbd hsn hk
    obtain ⟨has, -, hst⟩ := Tbl.supports_th (Cfg.supports_tbl hσ) hth
    have hr₁ : Supports (↑s : Set 𝔸) r₁ := by
      refine supports_iff_supp.2 ?_
      have := Cfg.supp_rest hσ
      rw [hW' _ _ _ hj] at this
      exact Finset.union_subset_left this
    have hk₁ : Supports (↑s : Set 𝔸) k₁ := by
      refine supports_iff_supp.2 ?_
      have := supp_subset hk
      rw [hW' _ _ _ hjk] at this
      exact Finset.union_subset_left this
    have h1 := Cfg.supports_setRest
      (Cfg.supports_withTbl hσ (Tbl.supports_thDel (Cfg.supports_tbl hσ) has)) hr₁
    have hlab : Supports (↑s : Set 𝔸) (MvLbl.node (.stop a p) : MvLbl 𝔸 W Fml Z) :=
      MvLbl.supports_iff.2
        (Finset.union_subset (Finset.singleton_subset_iff.2 has) (ThrE.supp_of_stopped hst))
    exact ⟨LzSt.proof_supports_iff.2 ⟨h1, Cfg.supports_prod h1
      (supports_iff_supp.2 (hN.supp_part hGs hq)) hprod, hq, hV, hP, hbd,
      Finset.union_subset hsn (MvLbl.supports_iff.1 hlab), hk₁⟩, hlab⟩

end Lazy

theorem Env.Named.proof_rest (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {hid : E.Q → Finset 𝔸}
    {F : E.Q → Prop}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    (hRs : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z r u, Rs z r u → Rs (π • z) (π • r) (π • u))
    (hN : E.Named G) (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    (hhid : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, hid (π • q) = (hid q).map π.toEmbedding) :
    (Env.rest M sem E G hid Rs F).Named G where
  part π _ x := LzSt.proof_shown_smul π x
  move π hπ x B N l acc x' hm := by
    obtain ⟨hm, hd1, hd2⟩ := hm
    refine ⟨?_, by rw [MvLbl.names_smul]; exact (Finset.disjoint_map _).2 hd1,
      by rw [MvLbl.names_smul]; exact (Finset.disjoint_map _).2 hd2⟩
    have hhd : Disjoint l.names (hid x.env) →
        Disjoint (π • l).names (hid (π • x : LzSt 𝔸 S W Fml Y E.Q).env) := fun h => by
      rw [MvLbl.names_smul]
      show Disjoint _ (hid (π • x.env))
      rw [hhid π hπ]
      exact (Finset.disjoint_map _).2 h
    rcases hm with ⟨hb, hacc, hh⟩ | ⟨hp, hB, hN', hacc, hh⟩ |
      ⟨l₀, hl, hbs, hpool, hwait, hpriv, hbd, hsn⟩
    · exact Or.inl ⟨hb.proof_smul hE hsem hRs hN hπ, fun h => hF π hπ _ (hacc h), hhd hh⟩
    · exact Or.inr (Or.inl ⟨hp.proof_smul hN hπ, by rw [hB, Finset.map_empty],
        by rw [hN', Finset.map_empty], hacc, hhd hh⟩)
    · obtain ⟨hsn, hpk⟩ := hsn
      refine Or.inr (Or.inr ⟨π • l₀, hl.smul_noRes π, hbs.smul hsem hN hπ, ?_, ?_, ?_, ?_, ?_, ?_⟩)
      · show π • x'.pool = π • x.pool
        rw [hpool]
      · show x'.wait.map π.toEmbedding = x.wait.map π.toEmbedding
        rw [hwait]
      · show x'.priv.map π.toEmbedding = x.priv.map π.toEmbedding
        rw [hpriv]
      · show x'.bound.map _ = x.bound.map _
        rw [hbd]
      · show x'.seen.map π.toEmbedding = x.seen.map π.toEmbedding ∪ B.map π.toEmbedding ∪ _
        rw [hsn, MvLbl.names_smul, Finset.map_union, Finset.map_union]
      · show π • x'.park = π • x.park
        rw [hpk]
  known x B N l acc x' hm := by
    obtain ⟨hm, -, -⟩ := hm
    rcases hm with ⟨hb, -⟩ | ⟨-, rfl, -, -⟩ | ⟨l₀, -, hbs, -⟩
    · exact hb.proof_known hW
    · exact Finset.empty_subset _
    · exact hbs.known hN
  made s x B N l acc x' hGs hx hm := by
    obtain ⟨hm, -, -⟩ := hm
    rcases hm with ⟨hb, -⟩ | ⟨hp, -, -, -⟩ | ⟨l₀, hl, hbs, -, hwait, hpriv, hbd, hsn, hpk⟩
    · exact hb.proof_made hW hM hI hN hGs hx
    · obtain ⟨h1, h2⟩ := hp.proof_made hW hN hGs hx
      have hss : s ⊆ s ∪ B ∪ l.given := Finset.subset_union_left.trans Finset.subset_union_left
      exact ⟨h1.mono (Finset.coe_subset.2 hss), h2.mono (Finset.coe_subset.2 hss)⟩
    · obtain ⟨hσ, hg, hq, hV, hP, hbd', hsn', hk⟩ := LzSt.proof_supports_iff.1 hx
      have hss : s ⊆ s ∪ B ∪ l.given := Finset.subset_union_left.trans Finset.subset_union_left
      have hB : B ⊆ s ∪ B ∪ l.given := Finset.subset_union_right.trans Finset.subset_union_left
      obtain ⟨h1, h2⟩ := hbs.made hN hGs (supports_pair hσ (supports_pair hg hq))
      obtain ⟨e1, e2⟩ := hl.names_noRes
      rw [← e1] at h1
      have hlab : l.names ⊆ s ∪ B ∪ l.given := by
        rw [e2, e1]
        exact MvLbl.supports_iff.1 h2
      refine ⟨LzSt.proof_supports_iff.2 ⟨fun π hπ => congrArg Prod.fst (h1 π hπ),
        fun π hπ => congrArg (fun y => y.2.1) (h1 π hπ),
        fun π hπ => congrArg (fun y => y.2.2) (h1 π hπ), ?_, ?_, ?_, ?_, ?_⟩,
        MvLbl.supports_iff.2 hlab⟩
      · rw [hwait]
        exact hV.trans hss
      · rw [hpriv]
        exact hP.trans hss
      · rw [hbd]
        exact fun b hb => ⟨hss (hbd' b hb).1, hss (hbd' b hb).2⟩
      · rw [hsn]
        exact Finset.union_subset (Finset.union_subset (hsn'.trans hss) hB) hlab
      · rw [hpk]
        exact hk.mono (Finset.coe_subset.2 hss)
  fresh x B N l acc x' hm := by
    obtain ⟨hm, -, -⟩ := hm
    rcases hm with ⟨hb, -⟩ | ⟨hp, -, -, -⟩ | ⟨l₀, hl, hbs, -⟩
    · rw [hb.proof_made_eq]
      exact Finset.empty_subset _
    · cases hp <;> exact Finset.empty_subset _
    · rw [hl.made_noRes]
      exact hbs.fresh hN

theorem Env.Named.proof_lazy (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {hid : E.Q → Finset 𝔸}
    {F : E.Q → Prop}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    (hRs : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z r u, Rs z r u → Rs (π • z) (π • r) (π • u))
    (hN : E.Named G) (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    (hhid : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, hid (π • q) = (hid q).map π.toEmbedding) :
    (Env.lazy M sem E G hid Rs F).Named G :=
  SSA.SC.Pool.Env.Named.late hW hsem (Env.Named.proof_rest hW hM hE hI hsem hRs hN hF hhid)
    (fun π _ _ _ _ h => h.proof_smul π) fun _ _ _ h => ⟨h.proof_made.1, fun s _ hs => h.proof_made.2 s hs⟩

section Conf

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {hid : E.Q → Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}

theorem Env.Conf.proof_rest :
    (Env.rest M sem E G hid Rs F).Conf fun x : LzSt 𝔸 S W Fml Y E.Q => x.wait := by
  refine ⟨fun x B N l acc x' hm => hm.2, fun x B N l acc x' hm => ?_⟩
  obtain ⟨hm, -, -⟩ := hm
  rcases hm with ⟨hb, -⟩ | ⟨hp, -, -, -⟩ | ⟨l₀, -, -, -, hwait, -⟩
  · exact hb.proof_grow
  · cases hp <;> exact Finset.subset_union_left
  · rw [hwait]
    exact Finset.subset_union_left

theorem Env.Conf.proof_lazy :
    (Env.lazy M sem E G hid Rs F).Conf
      (Sum.elim (fun x : LzSt 𝔸 S W Fml Y E.Q => x.wait)
        fun x : LzSt 𝔸 S W Fml Y E.Q × Part 𝔸 W Fml => x.1.wait) :=
  SSA.SC.Pool.Env.Conf.late Env.Conf.proof_rest fun _ _ _ h => h.proof_conf

theorem proof_rest_part_start (q : E.Q) (sn : Finset 𝔸) :
    (Env.rest M sem E G hid Rs F).part (LzSt.start S Y (E.part q) q sn) = E.part q := by
  show markHeld (_ \ ∅) (stripTok ∅ (E.part q)) = E.part q
  rw [stripTok_empty, Finset.sdiff_empty]
  exact markHeld_empty _

end Conf

end SSA.V2a3fbcd1.SC.Pool
