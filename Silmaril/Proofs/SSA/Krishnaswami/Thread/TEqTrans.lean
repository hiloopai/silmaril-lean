module

public import Silmaril.SSA.Krishnaswami.Thread.TEqTrans.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqTrans.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

section Gives

variable {sem : Fml → Set (Part 𝔸 W Fml)} {G G' G₂ : Finset 𝔸} {p p' : Part 𝔸 W Fml}
  {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k} {r : ThrKind.Ret 𝔸 k} {m : EndMode Fml}

omit [Infinite 𝔸] in
private theorem change_not_mem {a : 𝔸} (hd : Disjoint (insert a G) (G₂ \ G)) (ha : a ∉ G) :
    a ∉ G₂ := fun h =>
  Finset.disjoint_left.1 hd (Finset.mem_insert_self a G) (Finset.mem_sdiff.2 ⟨h, ha⟩)

omit [Infinite 𝔸] in
private theorem change_insert (a : 𝔸) : insert a G ⊆ G ∪ insert a G₂ := fun b hb => by
  simp only [Finset.mem_union, Finset.mem_insert] at hb ⊢
  tauto

omit [Infinite 𝔸] in
private theorem change_union (T : Finset 𝔸) : G ∪ T ⊆ G ∪ (G₂ ∪ T) := fun b hb => by
  simp only [Finset.mem_union] at hb ⊢
  tauto

theorem Gives.proof_change (h : Gives sem G p k v r m G' p') (hd : Disjoint G' (G₂ \ G)) :
    ∃ G₂', Gives sem G₂ p k v r m G₂' p' ∧ G₂ ⊆ G₂' ∧ G' ⊆ G ∪ G₂' := by
  cases k with
  | fork =>
    obtain ⟨pc, pp, hpc, hj, a, ha, rfl, h⟩ := h
    exact ⟨_, ⟨pc, pp, hpc, hj, a, change_not_mem hd ha, rfl, h⟩, Finset.subset_insert _ _,
      change_insert a⟩
  | stop => exact h.elim
  | join =>
    obtain ⟨Qf, p₀, pq, h1, h2, h3, hm, rfl⟩ := h
    exact ⟨_, ⟨Qf, p₀, pq, h1, h2, h3, hm, rfl⟩, Finset.subset_union_left, change_union _⟩
  | detach =>
    obtain ⟨Qf, h1, h2, hm, rfl⟩ := h
    exact ⟨_, ⟨Qf, h1, h2, hm, rfl⟩, subset_rfl, Finset.subset_union_left⟩
  | newlock =>
    obtain ⟨pR, p₀, h1, h2, h3, h4, hm, rfl⟩ := h
    exact ⟨_, ⟨pR, p₀, h1, h2, change_not_mem (𝔸 := 𝔸) hd h3, h4, hm, rfl⟩,
      Finset.subset_insert (α := 𝔸) r G₂, change_insert (𝔸 := 𝔸) r⟩
  | acquire =>
    obtain ⟨cl, p₀, pR, p₁, h1, h2, h3, h4, h5, hm, rfl⟩ := h
    exact ⟨_, ⟨cl, p₀, pR, p₁, h1, h2, h3, h4, h5, hm, rfl⟩, Finset.subset_union_left,
      change_union _⟩
  | release =>
    obtain ⟨cl, p₀, pR, p₁, h1, h2, h3, h4, h5, hm, rfl⟩ := h
    exact ⟨_, ⟨cl, p₀, pR, p₁, h1, h2, h3, h4, h5, hm, rfl⟩, subset_rfl,
      Finset.subset_union_left⟩
  | destroy =>
    obtain ⟨Rf, p₀, pR, h1, h2, h3, hm, rfl⟩ := h
    exact ⟨_, ⟨Rf, p₀, pR, h1, h2, h3, hm, rfl⟩, Finset.subset_union_left, change_union _⟩

end Gives

section Fin

variable {G G₁ G₂ G' G₁' G₂' Ga Gb G₀ D D₀ D'' B B'' N : Finset 𝔸}

omit [Infinite 𝔸] in
private theorem comp_disj (σ : FinPerm 𝔸) (hσ : ∀ a ∈ G, σ a = a)
    (hd : Disjoint (((G₁ ∪ G₂) \ G).map σ.toEmbedding) G') :
    Disjoint G' (G₁.map σ.toEmbedding \ G) ∧ Disjoint G' (G₂.map σ.toEmbedding \ G) := by
  have key : ∀ T : Finset 𝔸, T ⊆ G₁ ∪ G₂ → Disjoint G' (T.map σ.toEmbedding \ G) := by
    intro T hT
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨k1, k2⟩ := Finset.mem_sdiff.1 hb
    rw [FinPerm.mem_map] at k1
    refine Finset.disjoint_left.1 hd ?_ ha
    rw [FinPerm.mem_map]
    refine Finset.mem_sdiff.2 ⟨hT k1, fun hG => k2 ?_⟩
    have := hσ _ hG
    rw [FinPerm.apply_inv_self] at this
    rw [this]
    exact hG
  exact ⟨key G₁ Finset.subset_union_left, key G₂ Finset.subset_union_right⟩

omit [Infinite 𝔸] in
private theorem comp_sub (σ : FinPerm 𝔸) (hσ : ∀ a ∈ G, σ a = a) (hG : G ⊆ G₁ ∪ G₂)
    (h1 : G₁.map σ.toEmbedding ⊆ G₁') (h2 : G₂.map σ.toEmbedding ⊆ G₂') (h3 : G' ⊆ G ∪ G₁') :
    G' ⊆ G₁' ∪ G₂' := by
  have hGs : G ⊆ G₁' ∪ G₂' := fun a ha => by
    have e : σ⁻¹ a = a := FinPerm.inv_apply_of_fixes (hσ a ha)
    rcases Finset.mem_union.1 (hG ha) with h | h
    · exact Finset.mem_union_left _ (h1 (by rw [FinPerm.mem_map, e]; exact h))
    · exact Finset.mem_union_right _ (h2 (by rw [FinPerm.mem_map, e]; exact h))
  intro a ha
  rcases Finset.mem_union.1 (h3 ha) with h | h
  · exact hGs h
  · exact Finset.mem_union_left _ h

omit [Infinite 𝔸] in
private theorem back_sub (π : FinPerm 𝔸) (h1 : G.map π.toEmbedding ⊆ G₀) (h2 : G₀ ⊆ Ga ∪ Gb) :
    G ⊆ Ga.map π⁻¹.toEmbedding ∪ Gb.map π⁻¹.toEmbedding := fun a ha => by
  have h3 : π a ∈ Ga ∪ Gb := h2 (h1 (by rw [FinPerm.mem_map, FinPerm.inv_apply_self]; exact ha))
  rw [Finset.mem_union, FinPerm.mem_map, FinPerm.mem_map, inv_inv]
  exact Finset.mem_union.1 h3

end Fin

namespace Machine

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q Q₁ Q₂ : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp Sp₁ Sp₂ : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D D₁ D₂ : Finset 𝔸} {c c' c'' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem TEq.proof_endRel_comp (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hsemL : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) (hQ : Monotone Q) (hSp : Monotone Sp)
    {G G₁ G₂ : Finset 𝔸} {e e' e'' : Tree.End 𝔸 Fml S X} (hG : G ⊆ G₁ ∪ G₂)
    (hp : supp p ⊆ G) (hL : LocksPrecise sem p)
    (h₁ : EndRel sem (M.TEq sem) Q₁ Sp₁ G₁ e e' p)
    (h₂ : EndRel sem (M.TEq sem) Q₂ Sp₂ G₂ e' e'' p)
    (hs : ∀ t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X, e = Sum.inr t → M.SafeD sem Q Sp G t.1 p)
    (hs'' : ∀ t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X, e'' = Sum.inr t → M.SafeD sem Q Sp G t.1 p) :
    EndRel sem (fun Q Sp D c c' p => M.TransRel sem Q Sp D c c' p ∨ M.TEq sem Q Sp D c c' p)
      Q Sp G e e'' p := by
  rcases h₁ with ⟨x, rfl, rfl⟩ | ⟨t, t', k, v, κ, κ', rfl, rfl, e3, e4, hn₁⟩
  · rcases h₂ with ⟨x', hx, rfl⟩ | ⟨_, _, _, _, _, _, hx, -⟩
    · cases hx
      exact Or.inl ⟨x, rfl, rfl⟩
    · cases hx
  · rcases h₂ with ⟨x', hx, -⟩ | ⟨t₂, t'', k₂, v₂, κ₂, κ'', hx, rfl, e5, e6, hn₂⟩
    · cases hx
    · obtain rfl : t' = t₂ := Sum.inr.inj hx
      have hnode := e4.symm.trans e5
      cases Tree.node_act_inj hnode
      obtain rfl : κ' = κ₂ := Tree.node_inj hnode
      have hst := hs t rfl
      have hst'' := hs'' t'' rfl
      rw [e3] at hst
      rw [e6] at hst''
      refine Or.inr ⟨t, t'', k, v, κ, κ'', rfl, rfl, e3, e6, fun r m G' p' hg => ?_⟩
      -- the names of the middle, apart from those that the clause gives
      obtain ⟨σ, hσ, hσd⟩ := exists_fresh_perm ((G₁ ∪ G₂) \ G) G G' Finset.sdiff_disjoint
      obtain ⟨hd₁, hd₂⟩ := comp_disj σ hσ hσd
      have hσs : ∀ a ∈ (↑G : Set 𝔸), σ a = a := fun a ha => hσ a (Finset.mem_coe.1 ha)
      have fix : ∀ {κ₀ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X},
          Supports (↑G : Set 𝔸) (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ₀) →
          σ • v = v ∧ (fun r => σ • κ₀ (σ⁻¹ • r)) = κ₀ := fun {κ₀} hsup => by
        have h1 := (Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) σ (.inr k) v κ₀).symm.trans
          (hsup σ hσs)
        exact Tree.node_mk_inj h1
      obtain ⟨hv, hκ⟩ := fix hst.supports
      obtain ⟨-, hκ''⟩ := fix hst''.supports
      have hpσ : σ • p = p := smul_eq_of_fixes_supp fun a ha => hσ a (hp ha)
      have move : ∀ {Q₀ : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
          {Sp₀ : Finset 𝔸 → Set (Part 𝔸 W Fml)} {G₀ : Finset 𝔸}
          {κa κb : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X},
          NodeRel sem (M.TEq sem) Q₀ Sp₀ G₀ k v κa κb p →
          NodeRel sem (M.TEq sem) (fun D' => σ • Q₀ (D'.map σ⁻¹.toEmbedding))
            (fun D' => σ • Sp₀ (D'.map σ⁻¹.toEmbedding)) (G₀.map σ.toEmbedding) k v
            (fun r => σ • κa (σ⁻¹ • r)) (fun r => σ • κb (σ⁻¹ • r)) p :=
        fun {Q₀ Sp₀ G₀ κa κb} hn => by
          have := hn.smul (R' := M.TEq sem) (Q' := fun D' => σ • Q₀ (D'.map σ⁻¹.toEmbedding))
            (Sp' := fun D' => σ • Sp₀ (D'.map σ⁻¹.toEmbedding)) hsem σ
            fun m G' c c' p' hr => hr.smul hE hsem σ
              (m.post_perm σ fun D₁ y hy => by
                show σ • y ∈ σ • Q₀ ((D₁.map σ.toEmbedding).map σ⁻¹.toEmbedding)
                rw [FinPerm.map_map_inv]
                exact Set.smul_mem_smul_set hy)
              (m.stop_perm hsem σ fun D₁ y hy => by
                show σ • y ∈ σ • Sp₀ ((D₁.map σ.toEmbedding).map σ⁻¹.toEmbedding)
                rw [FinPerm.map_map_inv]
                exact Set.smul_mem_smul_set hy)
          rwa [hv, hpσ] at this
      have n₁ := move hn₁
      have n₂ := move hn₂
      rw [hκ] at n₁
      rw [hκ''] at n₂
      obtain ⟨G₁', hg₁, hsub₁, hsup₁⟩ := hg.proof_change hd₁
      obtain ⟨G₂', hg₂, hsub₂, -⟩ := hg.proof_change hd₂
      obtain ⟨hR, hsup, hL'⟩ := hst.unfold.gives hW hsemL hp hL hg
      obtain ⟨hR'', -, -⟩ := hst''.unfold.gives hW hsemL hp hL hg
      exact Or.inl ⟨_, G₁', G₂', _, _, _, _, comp_sub σ hσ hG hsub₁ hsub₂ hsup₁,
        n₁ r m G₁' p' hg₁, n₂ r m G₂' p' hg₂, m.post_mono hQ, m.stop_mono sem hSp, hsup, hL', hR,
        hR''⟩

theorem TEq.proof_trans' (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hsemL : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) (hQ : Monotone Q) (hSp : Monotone Sp)
    (hD : D ⊆ D₁ ∪ D₂) (hp : supp p ⊆ D) (hL : LocksPrecise sem p)
    (h₁ : M.TEq sem Q₁ Sp₁ D₁ c c' p) (h₂ : M.TEq sem Q₂ Sp₂ D₂ c' c'' p)
    (hs : M.SafeD sem Q Sp D c p) (hs'' : M.SafeD sem Q Sp D c'' p) :
    M.TEq sem Q Sp D c c'' p := by
  refine TEq.coind (M.TransRel sem) ?_ ⟨c', D₁, D₂, Q₁, Q₂, Sp₁, Sp₂, hD, h₁, h₂, hQ, hSp, hp, hL,
    hs, hs''⟩
  clear hD h₁ h₂ hQ hSp hp hL hs hs''
  rintro Q Sp D c c'' p ⟨c', D₁, D₂, Q₁, Q₂, Sp₁, Sp₂, hD, h₁, h₂, hQ, hSp, hp, hL, hs, hs''⟩
  have seg₁ := h₁.unfold.seg.mono (s' := D₁ ∪ D₂) Finset.subset_union_left fun _ _ _ _ h => h
  have seg₂ := h₂.unfold.seg.mono (s' := D₁ ∪ D₂) Finset.subset_union_right fun _ _ _ _ h => h
  have seg := (seg₁.trans seg₂).forget hE hI hW (Tree.supports_cut hs.supports)
    (Tree.supports_cut hs''.supports) (supp_fst_sub hp)
  refine ⟨hp, hs, hs'', seg.mono_exits ?_⟩
  rintro E _ D₀ q hD₀ hN hq hfit B N e h₁ q₁ B'' e'' ex ex''
    ⟨π, G₀, hπ, hG₀, Ga, Gb, e', hGab, ra, rb⟩
  have hπ' : ∀ a ∈ D, π⁻¹ a = a := fun a ha => FinPerm.inv_apply_of_fixes (hπ a ha)
  -- the names of the configurations, and the safety of the two ends
  have kn : AKnown E D₀ (Tree.cut c) p.1 q :=
    ⟨hN, (Tree.supports_cut hs.supports).mono (Finset.coe_subset.2 hD₀),
      (supp_fst_sub hp).trans hD₀, hq⟩
  have kn'' : AKnown E D₀ (Tree.cut c'') p.1 q :=
    ⟨hN, (Tree.supports_cut hs''.supports).mono (Finset.coe_subset.2 hD₀),
      (supp_fst_sub hp).trans hD₀, hq⟩
  obtain ⟨Da, hDa, -, hta⟩ := SafeD.aexits (τ := p.2) hI hW ex rfl kn hD₀ hs
  obtain ⟨Db, hDb, -, htb⟩ := SafeD.aexits (τ := p.2) hI hW ex'' rfl kn'' hD₀ hs''
  have hsp : supp ((h₁, p.2) : Part 𝔸 W Fml) ⊆ D₀ ∪ N ∪ (B ∪ B'') := by
    rw [supp_prod]
    exact Finset.union_subset ((ex.known hI hW kn).part.trans ends_sub_left)
      (((supp_snd_sub hp).trans hD₀).trans
        (Finset.subset_union_left.trans Finset.subset_union_left))
  -- the two relations on ends, back through the permutation
  have back : ∀ {Q₀ : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp₀ : Finset 𝔸 → Set (Part 𝔸 W Fml)}
      {G₁ : Finset 𝔸} {ea eb : Tree.End 𝔸 Fml S X},
      EndRel sem (M.TEq sem) Q₀ Sp₀ G₁ ea eb (π • h₁, p.2) →
      EndRel sem (M.TEq sem) (fun D' => π⁻¹ • Q₀ (D'.map π⁻¹⁻¹.toEmbedding))
        (fun D' => π⁻¹ • Sp₀ (D'.map π⁻¹⁻¹.toEmbedding)) (G₁.map π⁻¹.toEmbedding) (π⁻¹ • ea)
        (π⁻¹ • eb) (h₁, p.2) := fun {Q₀ Sp₀ G₁ ea eb} he => by
    have := he.smul (R' := M.TEq sem) (Q' := fun D' => π⁻¹ • Q₀ (D'.map π⁻¹⁻¹.toEmbedding))
      (Sp' := fun D' => π⁻¹ • Sp₀ (D'.map π⁻¹⁻¹.toEmbedding)) hsem π⁻¹
      fun m G' c c' p' hr => hr.smul hE hsem π⁻¹
        (m.post_perm π⁻¹ fun D₁ y hy => by
          show π⁻¹ • y ∈ π⁻¹ • Q₀ ((D₁.map π⁻¹.toEmbedding).map π⁻¹⁻¹.toEmbedding)
          rw [FinPerm.map_map_inv]
          exact Set.smul_mem_smul_set hy)
        (m.stop_perm hsem π⁻¹ fun D₁ y hy => by
          show π⁻¹ • y ∈ π⁻¹ • Sp₀ ((D₁.map π⁻¹.toEmbedding).map π⁻¹⁻¹.toEmbedding)
          rw [FinPerm.map_map_inv]
          exact Set.smul_mem_smul_set hy)
    have e4 : π⁻¹ • ((π • h₁, p.2) : Part 𝔸 W Fml) = (h₁, p.2) := by
      show (π⁻¹ • π • h₁, π⁻¹ • p.2) = _
      rw [inv_smul_smul, smul_eq_of_fixes_supp fun a ha => hπ' a (supp_snd_sub hp ha)]
    rwa [e4] at this
  have ra' := back ra
  have rb' := back rb
  rw [inv_smul_smul] at ra' rb'
  refine TEq.proof_endRel_comp hE hW hsem hsemL hQ hSp (back_sub π hG₀ hGab) hsp hL ra' rb'
    (fun t et => ?_) (fun t et => ?_)
  · exact ((hta t et).1).weaken (hDa.trans (ends_sub_left (B' := B''))) (fun _ _ h => hQ h) fun _ _ h => hSp h
  · exact ((htb t et).1).weaken (hDb.trans (ends_sub_right (B := B))) (fun _ _ h => hQ h) fun _ _ h => hSp h

theorem TEq.proof_forget (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hsemL : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) (hQ : Monotone Q) (hSp : Monotone Sp)
    (hp : supp p ⊆ D) (hL : LocksPrecise sem p) (h : M.TEq sem Q₁ Sp₁ D₁ c c' p)
    (hs : M.SafeD sem Q Sp D c p) (hs' : M.SafeD sem Q Sp D c' p) : M.TEq sem Q Sp D c c' p :=
  TEq.proof_trans' hE hI hW hsem hsemL hQ hSp Finset.subset_union_right hp hL h
    (TEq.refl hI hW hsemL hQ hSp hp hL hs') hs hs'

theorem TEq.proof_forget_names (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hsemL : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) {Q₀ : Set (X × Part 𝔸 W Fml)}
    {S₀ : Set (Part 𝔸 W Fml)} {s : Finset 𝔸} (hQ : Supports (↑D : Set 𝔸) Q₀)
    (hS : Supports (↑D : Set 𝔸) S₀) (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c') (hp : supp p ⊆ D) (hL : LocksPrecise sem p)
    (h : M.TEq sem (fun _ => Q₀) (fun _ => S₀) (D ∪ s) c c' p) :
    M.TEq sem (namesPost Q₀) (namesStop S₀) D c c' p :=
  TEq.proof_forget hE hI hW hsem hsemL (fun _ _ h _ hy => ⟨hy.1, hy.2.trans h⟩)
    (fun _ _ h _ hy => ⟨hy.1, hy.2.trans h⟩) hp hL h
    (h.unfold.safe.forget_names hE hW hsem hQ hS hc hp)
    (h.unfold.safe'.forget_names hE hW hsem hQ hS hc' hp)

end Machine

end SSA
