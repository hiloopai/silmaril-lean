module

public import Silmaril.SSA.Krishnaswami.Par.SafeSpawn.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/SafeSpawn.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

attribute [local instance] instNominalPUnit

theorem Safe.proof_frame {I : Set W} {D : Finset 𝔸} {c : Tree S.R X} {h f k : W}
    {Q : Finset 𝔸 → Set (X × W)} (hs : M.Safe I D c h Q) (hj : Join h f k) :
    M.Safe I D c k (framePost Q f) := by
  refine ⟨fun D c k => ∃ h, Join h f k ∧ M.Safe I D c h Q, ⟨h, hj, hs⟩, ?_⟩
  rintro D c k ⟨h, hj, hs⟩
  obtain ⟨hsup, hret, hstep⟩ := hs.unfold
  refine ⟨hsup, fun x e => ⟨h, hj, hret x e⟩, fun s ks g w hsI hjs hg => ?_⟩
  obtain ⟨hs₁, g₁, hj₁, hg₁, hw₁⟩ := join_part hj hjs hg
  obtain ⟨hnf, hst⟩ := hstep s hs₁ g₁ w hsI hj₁ hw₁
  refine ⟨hnf, fun B N c' w' hs₀ hB => ?_⟩
  obtain ⟨h', s', hs', hI', hj', hw', hr⟩ := hst B N c' w' hs₀ hB
  obtain ⟨kk', ks', hkk', hks', hgw'⟩ := join_unpart hj' hg₁ hw'
  exact ⟨kk', s', ks', hI', hks', hgw', h', hkk', hr⟩

section Race

variable {U Z : Type u} [Nominal 𝔸 U] [Nominal 𝔸 Z]

theorem Safe.proof_race (𝒮 : M.Sched) {I : Set W} {D : Finset 𝔸} {t : Tree S.R U} {d : Tree S.R Z}
    {h₁ h₂ k : W} {T : Finset 𝔸 → Set (U × W)} {Q : Finset 𝔸 → Set (Z × W)}
    (hT : Monotone T) (hQ : Monotone Q) (s₁ : M.Safe I D t h₁ T) (s₂ : M.Safe I D d h₂ Q)
    (hj : Join h₁ h₂ k) : M.Safe I D (𝒮.race t d) k (racePost M I T Q) := by
  classical
  let R : Finset 𝔸 → Tree S.R (Z × FsTree 𝔸 S U) → W → Prop := fun D e k =>
    ∃ (t : Tree S.R U) (d : Tree S.R Z) (h₁ h₂ : W), Join h₁ h₂ k ∧ M.Safe I D t h₁ T ∧
      M.Safe I D d h₂ Q ∧
      (e = 𝒮.race t d ∨ e = 𝒮.raceL t d ∨ (e = 𝒮.raceR t d ∧ ∀ z, d ≠ Tree.ret z))
  have hL : ∀ (D : Finset 𝔸) (t : Tree S.R U) (d : Tree S.R Z) (h₁ h₂ k : W), Join h₁ h₂ k →
      M.Safe I D t h₁ T → M.Safe I D d h₂ Q → M.SafeF I (racePost M I T Q) R D (𝒮.raceL t d) k := by
    intro D t d h₁ h₂ k hj s₁ s₂
    have hsup : Supports (↑D : Set 𝔸) (𝒮.raceL t d) := fun π hπ => by
      rw [𝒮.smul_raceL, s₁.supports π hπ, s₂.supports π hπ]
    exact safeF_side (R := R) (QV := racePost M I T Q) hT hQ
      (fun D t u h₁ h₂ kk hj st su => ⟨t, u, h₁, h₂, hj, st, su, Or.inl rfl⟩)
      (fun D x u h₁ h₂ kk hj st su => ⟨Tree.ret x, u, h₁, h₂, hj, st, su, Or.inr (Or.inl rfl)⟩)
      (fun D x y h₁ h₂ kk hj m₁ m₂ => ⟨h₁, h₂, hj, by
        show M.Safe I D (Tree.fs 𝔸 (Tree.ret x)).1 h₁ T
        rw [Tree.fs_val m₁.supports]
        exact m₁, m₂.ret_mem⟩) hsup s₁ s₂ hj
  refine ⟨R, ⟨t, d, h₁, h₂, hj, s₁, s₂, Or.inl rfl⟩, ?_⟩
  rintro D e k ⟨t, d, h₁, h₂, hj, s₁, s₂, rfl | rfl | ⟨rfl, hd⟩⟩
  · have hsup : Supports (↑D : Set 𝔸) (𝒮.race t d) := fun π hπ => by
      rw [𝒮.smul_race, s₁.supports π hπ, s₂.supports π hπ]
    by_cases hd : ∃ z, d = Tree.ret z
    · obtain ⟨z, rfl⟩ := hd
      rw [𝒮.race_ret] at hsup ⊢
      refine safeF_ret hsup ⟨h₁, h₂, hj, ?_, s₂.ret_mem⟩
      show M.Safe I D (Tree.fs 𝔸 t).1 h₁ T
      rw [Tree.fs_val s₁.supports]
      exact s₁
    · have hd' : ∀ z, d ≠ Tree.ret z := fun z e => hd ⟨z, e⟩
      by_cases ht : ∃ u, t = Tree.ret u
      · obtain ⟨u, rfl⟩ := ht
        rw [𝒮.race_eq_raceL]
        exact hL D _ d h₁ h₂ k hj s₁ s₂
      · have ht' : ∀ u, t ≠ Tree.ret u := fun u e => ht ⟨u, e⟩
        refine ⟨hsup, fun z e => ?_, fun s hs g w hsI hjs hg =>
          ⟨fun a κ e => ?_, fun B N c' w' hst hB => ?_⟩⟩
        · rw [𝒮.race_eq ht' hd'] at e
          exact (Tree.ret_ne_node z _ _ e.symm).elim
        · rw [𝒮.race_eq ht' hd'] at e
          obtain rfl := Tree.node_act_inj e
          rw [𝒮.step_eq]
          exact Option.some_ne_none _
        · obtain ⟨a, κ, O, b, e, hstep, hmem, hsub, -, -, rfl, rfl⟩ := hst
          rw [𝒮.race_eq ht' hd'] at e
          obtain rfl := Tree.node_act_inj e
          obtain rfl := Tree.node_inj e
          obtain ⟨-, rfl, hb⟩ := 𝒮.mem_inv hstep hmem hsub
          have hup : D ⊆ D ∪ supp w' ∪ supp (b, w') :=
            Finset.subset_union_left.trans Finset.subset_union_left
          refine ⟨k, s, hs, hsI, hjs, hg, t, d, h₁, h₂, hj, s₁.mono hT hup, s₂.mono hQ hup, ?_⟩
          rcases hb with rfl | rfl
          · exact Or.inr (Or.inl (ite_eq_left rfl))
          · exact Or.inr (Or.inr ⟨ite_eq_right fun e => 𝒮.ne e.symm, hd'⟩)
  · exact hL D t d h₁ h₂ k hj s₁ s₂
  · have hsup : Supports (↑D : Set 𝔸) (𝒮.raceR t d) := fun π hπ => by
      rw [𝒮.smul_raceR, s₁.supports π hπ, s₂.supports π hπ]
    rcases Tree.cases d with rfl | ⟨z, rfl⟩ | ⟨a, κ, rfl⟩
    · show M.SafeF I _ R D (Tree.side _ _ ⊥ t) k
      rw [Tree.side_bot]
      exact safeF_bot _ _ _ _ _
    · exact (hd z rfl).elim
    · exact safeF_side_node (R := R) (QV := racePost M I T Q) hT
        (fun D d' t' h₂ h₁ kk hj sd st => ⟨t', d', h₁, h₂, join_comm hj, st, sd, Or.inl rfl⟩)
        hsup s₂ s₁ (join_comm hj)

end Race

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_monotone_thPost : Monotone (thPost 𝔸 W) := monotone_const

omit [Nominal 𝔸 X] in
theorem proof_monotone_spawnPost {I : Set W} {Q : Finset 𝔸 → Set (X × W)} (hQ : Monotone Q) :
    Monotone (spawnPost M I Q) := by
  rintro D D' hD p ⟨h₁, h₂, hj, hm, hs⟩
  exact ⟨h₁, h₂, hj, hQ hD hm, hs.mono proof_monotone_thPost hD⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_supports_ret_unit (D : Finset 𝔸) :
    Supports (↑D : Set 𝔸) (Tree.ret PUnit.unit : Tree S.R PUnit.{u + 1}) :=
  fun π _ => Tree.smul_ret π _

theorem proof_safe_ret_unit (I : Set W) (D : Finset 𝔸) :
    M.Safe I D (Tree.ret PUnit.unit : Tree S.R PUnit.{u + 1}) emp (thPost 𝔸 W) :=
  safe_ret (proof_supports_ret_unit D) rfl

theorem Safe.proof_join2 (𝒮 : M.Sched) {I : Set W} {D : Finset 𝔸} {t₁ t₂ : Tree S.R PUnit.{u + 1}}
    {h₁ h₂ k : W} (s₁ : M.Safe I D t₁ h₁ (thPost 𝔸 W)) (s₂ : M.Safe I D t₂ h₂ (thPost 𝔸 W))
    (hj : Join h₁ h₂ k) : M.Safe I D (𝒮.join2 t₁ t₂) k (thPost 𝔸 W) := by
  refine Safe.bind (sd := ∅) (fun π _ x => Tree.smul_ret π _) (Finset.empty_subset _)
    (Safe.inter 𝒮 proof_monotone_thPost proof_monotone_thPost s₁ s₂ hj) ?_
  intro D' x h' _ _ hmx
  obtain ⟨e₁, e₂, hje, m₁, m₂⟩ := hmx
  have h1 : e₁ = emp := m₁
  have h2 : e₂ = emp := m₂
  subst h1 h2
  obtain rfl : h' = emp := join_func hje (join_emp emp)
  exact proof_safe_ret_unit I D'

theorem Safe.proof_spawn {I : Set W} {D : Finset 𝔸} {t : Tree S.R PUnit.{u + 1}} {h : W}
    (s : M.Safe I D t h (thPost 𝔸 W)) :
    M.Safe I D (Sched.spawnR 𝔸 t) h (spawnPost M I (thPost 𝔸 W)) := by
  refine safe_ret (fun π hπ => ?_) ⟨emp, h, join_comm (join_emp h), rfl, ?_⟩
  · show π • Tree.ret (PUnit.unit, Tree.fs 𝔸 t) = Tree.ret (PUnit.unit, Tree.fs 𝔸 t)
    rw [Tree.smul_ret]
    show Tree.ret (π • PUnit.unit, π • Tree.fs 𝔸 t) = _
    rw [Tree.smul_fs, s.supports π hπ]
  · show M.Safe I D (Tree.fs 𝔸 t).1 h (thPost 𝔸 W)
    rw [Tree.fs_val s.supports]
    exact s

theorem Safe.proof_lift {I : Set W} {D : Finset 𝔸} {c : Tree S.R X} {h : W}
    {Q : Finset 𝔸 → Set (X × W)} (s : M.Safe I D c h Q) :
    M.Safe I D (Sched.lift 𝔸 c) h (spawnPost M I Q) := by
  refine Safe.bind (sd := ∅) (fun π _ x => ?_) (Finset.empty_subset _) s ?_
  · rw [Tree.smul_ret]
    show Tree.ret (π • x, π • Tree.fs 𝔸 (Tree.ret PUnit.unit)) = _
    rw [Tree.smul_fs, Tree.smul_ret]
  · intro D' x h' _ hx hm
    refine safe_ret (fun π hπ => ?_) ⟨h', emp, join_emp h', hm, ?_⟩
    · rw [Tree.smul_ret]
      show Tree.ret (π • x, π • Tree.fs 𝔸 (Tree.ret PUnit.unit)) = _
      rw [Tree.smul_fs, Tree.smul_ret, Tree.ret_inj ((Tree.smul_ret π x).symm.trans (hx π hπ))]
    · show M.Safe I D' (Tree.fs 𝔸 (Tree.ret PUnit.unit)).1 emp (thPost 𝔸 W)
      rw [fs_ret_val]
      exact proof_safe_ret_unit I D'

omit [Infinite 𝔸] in
theorem proof_supports_ret_pair {D : Finset 𝔸} {x : X} {t : Th 𝔸 S}
    (h : Supports (↑D : Set 𝔸) (Tree.ret (x, t) : Tree S.R (X × Th 𝔸 S))) :
    Supports (↑D : Set 𝔸) (Tree.ret x : Tree S.R X) ∧ Supports (↑D : Set 𝔸) t := by
  have key : ∀ π : FinPerm 𝔸, (∀ a ∈ (↑D : Set 𝔸), π a = a) → π • x = x ∧ π • t = t :=
    fun π hπ => Prod.mk.inj (Tree.ret_inj ((Tree.smul_ret π (x, t)).symm.trans (h π hπ)))
  exact ⟨fun π hπ => by rw [Tree.smul_ret, (key π hπ).1], fun π hπ => (key π hπ).2⟩

theorem Sched.proof_smul_after (𝒮 : M.Sched) (π : FinPerm 𝔸) (q : (Y × Th 𝔸 S) × Th 𝔸 S) :
    π • (𝒮.after q : Tree S.R (Y × Th 𝔸 S)) = 𝒮.after (π • q) := by
  unfold Sched.after
  rw [Tree.smul_ret]
  show Tree.ret (π • q.1.1, π • Tree.fs 𝔸 (𝒮.join2 q.2.1 q.1.2.1)) = _
  rw [Tree.smul_fs, 𝒮.smul_join2]
  rfl

theorem Sched.proof_funSupports_seqS (𝒮 : M.Sched) {k : X → Tree S.R (Y × Th 𝔸 S)} {sk : Finset 𝔸}
    (hk : FunSupports (↑sk : Set 𝔸) k) :
    FunSupports (↑sk : Set 𝔸) fun p : X × Th 𝔸 S =>
      Tree.bind (𝒮.race p.2.1 (k p.1)) 𝒮.after := fun π hπ p => by
  show π • Tree.bind (𝒮.race p.2.1 (k p.1)) 𝒮.after = _
  rw [Tree.smul_bind, 𝒮.smul_race, hk π hπ]
  congr 1
  funext q
  rw [𝒮.proof_smul_after, smul_inv_smul]

theorem Safe.proof_seqS (𝒮 : M.Sched) {I : Set W} {D : Finset 𝔸} {c : Tree S.R (X × Th 𝔸 S)}
    {k : X → Tree S.R (Y × Th 𝔸 S)} {h : W} {Q : Finset 𝔸 → Set (X × W)}
    {Q' : Finset 𝔸 → Set (Y × W)} (hQ' : Monotone Q') {sk : Finset 𝔸}
    (hk : FunSupports (↑sk : Set 𝔸) k) (hsk : sk ⊆ D) (hc : M.Safe I D c h (spawnPost M I Q))
    (hkS : ∀ D' x h', D ⊆ D' → Supports (↑D' : Set 𝔸) (Tree.ret x : Tree S.R X) →
      (x, h') ∈ Q D' → M.Safe I D' (k x) h' (spawnPost M I Q')) :
    M.Safe I D (𝒮.seqS c k) h (spawnPost M I Q') := by
  refine Safe.bind (Q := spawnPost M I Q) (𝒮.proof_funSupports_seqS hk) hsk hc ?_
  intro D' p h' hDD hp hmp
  obtain ⟨x, t⟩ := p
  obtain ⟨h₁, h₂, hj, hm, hth⟩ := hmp
  obtain ⟨hx, -⟩ := proof_supports_ret_pair hp
  have hrace := Safe.proof_race 𝒮 proof_monotone_thPost (proof_monotone_spawnPost hQ') hth
    (hkS D' x h₁ hDD hx hm) (join_comm hj)
  refine Safe.bind (sd := ∅) (fun π _ q => 𝒮.proof_smul_after π q) (Finset.empty_subset _) hrace ?_
  intro D'' q k' _ hq hmq
  obtain ⟨⟨y, t₂⟩, t₁⟩ := q
  obtain ⟨k₁, k₂, hjk, st₁, a, b, hab, hya, st₂⟩ := hmq
  obtain ⟨kb, hkb, hkb'⟩ := join_assoc' hjk (join_comm hab)
  have hj2 : Supports (↑D'' : Set 𝔸) (𝒮.join2 t₁.1 t₂.1) := fun π hπ => by
    rw [𝒮.smul_join2, st₁.supports π hπ, st₂.supports π hπ]
  refine safe_ret (fun π hπ => ?_) ⟨a, kb, join_comm hkb', hya, ?_⟩
  · have := hq π hπ
    show π • 𝒮.after ((y, t₂), t₁) = 𝒮.after ((y, t₂), t₁)
    rw [𝒮.proof_smul_after, Tree.ret_inj ((Tree.smul_ret π _).symm.trans this)]
  · show M.Safe I D'' (Tree.fs 𝔸 (𝒮.join2 t₁.1 t₂.1)).1 kb (thPost 𝔸 W)
    rw [Tree.fs_val hj2]
    exact Safe.proof_join2 𝒮 st₁ st₂ hkb

theorem Safe.proof_close {I : Set W} {D : Finset 𝔸} {c : Tree S.R (X × Th 𝔸 S)} {h : W}
    {Q : Finset 𝔸 → Set (X × W)} (hQ : Monotone Q) (hc : M.Safe I D c h (spawnPost M I Q)) :
    M.Safe I D (Sched.close c) h Q := by
  have hd : FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸) fun p : X × Th 𝔸 S =>
      Tree.bind p.2.1 fun _ => (Tree.ret p.1 : Tree S.R X) := fun π _ p => by
    show π • Tree.bind p.2.1 (fun _ => (Tree.ret p.1 : Tree S.R X)) = _
    rw [Tree.smul_bind]
    congr 1
    funext u
    rw [Tree.smul_ret]
    rfl
  refine Safe.bind (Q := spawnPost M I Q) hd (Finset.empty_subset _) hc ?_
  intro D' p h' _ hp hmp
  obtain ⟨x, t⟩ := p
  obtain ⟨h₁, h₂, hj, hm, hth⟩ := hmp
  obtain ⟨hx, -⟩ := proof_supports_ret_pair hp
  refine Safe.bind (sd := D') (fun π hπ u => ?_) subset_rfl (hth.proof_frame (join_comm hj)) ?_
  · show π • (Tree.ret x : Tree S.R X) = Tree.ret x
    exact hx π hπ
  · intro D'' u k' hDD _ hmu
    obtain ⟨e, hje, he⟩ := hmu
    have he' : e = emp := he
    subst he'
    obtain rfl : h₁ = k' := join_func (join_comm (join_emp h₁)) hje
    exact safe_ret (supports_mono hDD hx) (hQ hDD hm)

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 X] [Nominal 𝔸 Y] [NomSepAlg 𝔸 W] in
theorem proof_monotone_sumPost {Q : Finset 𝔸 → Set (Y × W)} {J : Finset 𝔸 → Set (X × W)}
    (hQ : Monotone Q) (hJ : Monotone J) : Monotone fun D => sumPost (Q D) (J D) := by
  rintro D D' hD ⟨z, k⟩ hm
  cases z with
  | inl y => exact hQ hD hm
  | inr x => exact hJ hD hm

omit [Infinite 𝔸] in
theorem proof_smul_turn (π : FinPerm 𝔸) (q : (Y ⊕ X) × Th 𝔸 S) :
    π • (turn q : Tree S.R ((Y × Th 𝔸 S) ⊕ (X × Th 𝔸 S))) = turn (π • q) := by
  obtain ⟨z, t⟩ := q
  unfold turn
  rw [Tree.smul_ret]
  cases z <;> rfl

theorem Safe.proof_iterS (𝒮 : M.Sched) {I : Set W} {c : X → Tree S.R ((Y ⊕ X) × Th 𝔸 S)}
    {sc : Finset 𝔸} (hcs : FunSupports (↑sc : Set 𝔸) c) {Q : Finset 𝔸 → Set (Y × W)}
    {J : Finset 𝔸 → Set (X × W)} (hQ : Monotone Q) (hJ : Monotone J)
    (hc : ∀ D x h, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : Tree S.R X) → (x, h) ∈ J D →
      M.Safe I D (c x) h (spawnPost M I fun D => sumPost (Q D) (J D)))
    {D : Finset 𝔸} {p : X × Th 𝔸 S} {h : W} (hsc : sc ⊆ D)
    (hp : Supports (↑D : Set 𝔸) (Tree.ret p : Tree S.R (X × Th 𝔸 S)))
    (hm : (p, h) ∈ spawnPost M I J D) : M.Safe I D (𝒮.iterS c p) h (spawnPost M I Q) := by
  have hbody : 𝒮.iterS c p = Tree.dagger
      (fun p => Tree.bind (Tree.bind (𝒮.race p.2.1 (c p.1)) 𝒮.after) turn) p := by
    unfold Sched.iterS
    congr 1
    funext p
    unfold Sched.seqS
    rw [Tree.ret_bind]
    rfl
  have hturn : FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸)
      (turn : (Y ⊕ X) × Th 𝔸 S → Tree S.R ((Y × Th 𝔸 S) ⊕ (X × Th 𝔸 S))) :=
    fun π _ q => proof_smul_turn π q
  have hsup : FunSupports (↑sc : Set 𝔸) fun p : X × Th 𝔸 S =>
      Tree.bind (Tree.bind (𝒮.race p.2.1 (c p.1)) 𝒮.after) turn :=
    ((𝒮.proof_funSupports_seqS hcs).bind hturn).mono (by rw [Finset.coe_empty, Set.union_empty])
  rw [hbody]
  refine Safe.dagger (J := spawnPost M I J) hsup (fun D p h hscD hp hm => ?_) hsc hp hm
  have hseq : M.Safe I D (𝒮.seqS (Tree.ret p) c) h
      (spawnPost M I fun D => sumPost (Q D) (J D)) :=
    Safe.proof_seqS 𝒮 (proof_monotone_sumPost hQ hJ) hcs hscD (safe_ret hp hm)
      fun D' x h' hDD hx hm' => hc D' x h' (hscD.trans hDD) hx hm'
  have e : 𝒮.seqS (Tree.ret p) c = Tree.bind (𝒮.race p.2.1 (c p.1)) 𝒮.after := by
    unfold Sched.seqS
    rw [Tree.ret_bind]
  rw [e] at hseq
  refine Safe.bind (sd := ∅) hturn (Finset.empty_subset _) hseq ?_
  intro D' q k' _ hq hmq
  obtain ⟨⟨z, t⟩, rfl⟩ : ∃ q' : (Y ⊕ X) × Th 𝔸 S, q' = q := ⟨q, rfl⟩
  obtain ⟨h₁, h₂, hj, hm₁, hth⟩ := hmq
  have hsupp : Supports (↑D' : Set 𝔸)
      (turn (z, t) : Tree S.R ((Y × Th 𝔸 S) ⊕ (X × Th 𝔸 S))) := fun π hπ => by
    rw [proof_smul_turn, Tree.ret_inj ((Tree.smul_ret π _).symm.trans (hq π hπ))]
  cases z with
  | inl y => exact safe_ret hsupp ⟨h₁, h₂, hj, hm₁, hth⟩
  | inr x => exact safe_ret hsupp ⟨h₁, h₂, hj, hm₁, hth⟩

end Machine

end SSA
