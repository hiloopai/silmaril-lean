module

public import Silmaril.SSA.Krishnaswami.Par.Known.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Known.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

section Kn

variable {𝔸 : Type u}

variable [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_supp_kn_none : supp (𝔸 := 𝔸) (Kn.none : Kn 𝔸) = ∅ :=
  Finset.subset_empty.1 (supp_subset (t := ∅) fun _ _ => rfl)

theorem proof_supp_kn_some (K : Finset 𝔸) : supp (𝔸 := 𝔸) (Kn.some K) = K := by
  apply Finset.Subset.antisymm
  · exact supp_subset (Kn.supports_some K)
  · intro a ha
    by_contra hn
    obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (K ∪ supp (𝔸 := 𝔸) (Kn.some K))
    rw [Finset.mem_union, not_or] at hb
    have h : FinPerm.swap a b • Kn.some K = Kn.some K :=
      smul_eq_of_fixes_supp fun c hc =>
        FinPerm.swap_apply_of_ne_of_ne (fun e => hn (e ▸ hc)) (fun e => hb.2 (e ▸ hc))
    rw [Kn.smul_some] at h
    have h' : K.map (FinPerm.swap a b).toEmbedding = K := Kn.some.inj h
    have hm : b ∈ K.map (FinPerm.swap a b).toEmbedding := by
      rw [FinPerm.mem_map, FinPerm.swap_inv, FinPerm.swap_apply_right]
      exact ha
    rw [h'] at hm
    exact hb.1 hm

variable {W : Type u} [NomSepAlg 𝔸 W]

omit [Infinite 𝔸] in
theorem proof_known_join_some {h : W} {K : Finset 𝔸} {g w : W × Kn 𝔸} :
    Join ((h, (Kn.some K : Kn 𝔸)) : W × Kn 𝔸) g w ↔
      Join h g.1 w.1 ∧ g.2 = (Kn.none : Kn 𝔸) ∧ w.2 = (Kn.some K : Kn 𝔸) := by
  constructor
  · rintro ⟨hj, ⟨e, -⟩ | ⟨e1, e2⟩⟩
    · cases e
    · exact ⟨hj, e1, e2⟩
  · rintro ⟨hj, e1, e2⟩
    exact ⟨hj, Or.inr ⟨e1, e2⟩⟩

theorem proof_supp_knownState (w : W) (K : Finset 𝔸) :
    supp (𝔸 := 𝔸) (w, (Kn.some K : Kn 𝔸)) = supp w ∪ K := by
  rw [supp_prod, proof_supp_kn_some]

theorem proof_knownAlg_W1 (hW1 : NomSepAlg.W1 𝔸 W) : NomSepAlg.W1 𝔸 (W × Kn 𝔸) := by
  rintro ⟨h, k⟩ ⟨g, k'⟩ ⟨w, k''⟩ ⟨hj, hk⟩
  rw [supp_prod, supp_prod, supp_prod, hW1 _ _ _ hj]
  dsimp only at hk
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [proof_supp_kn_none]
    ext x
    simp only [Finset.mem_union, Finset.notMem_empty, or_false]
    tauto
  · rw [proof_supp_kn_none]
    ext x
    simp only [Finset.mem_union, Finset.notMem_empty, or_false]
    tauto

theorem proof_knownAlg_W2 (hW2 : NomSepAlg.W2 𝔸 W) : NomSepAlg.W2 𝔸 (W × Kn 𝔸) := by
  rintro ⟨p, kp⟩ ⟨w, kw⟩ π C C' ⟨⟨wp, kwp⟩, hj, hk⟩ hd h1 h2 h3
  obtain ⟨wp', hj'⟩ := hW2 p w π C C' ⟨wp, hj⟩ (hd.mono_right (by
    intro x
    simp only [Finset.mem_union, supp_prod]
    tauto)) h1 h2 h3
  dsimp only at hk
  rcases hk with ⟨e1, -⟩ | ⟨e1, -⟩
  · exact ⟨(wp', π • kp), hj', Or.inl ⟨e1, rfl⟩⟩
  · exact ⟨(wp', kw), hj', Or.inr ⟨by show π • kp = Kn.none; rw [e1]; rfl, rfl⟩⟩

end Kn

section Sets

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {A W : Type u} [Nominal 𝔸 A] [NomSepAlg 𝔸 W]

theorem proof_keepSet_smul (π : FinPerm 𝔸) {O : Set (Res 𝔸 (A × W))} {k : Kn 𝔸}
    {o : Res 𝔸 (A × (W × Kn 𝔸))} (h : o ∈ keepSet O k) :
    π • o ∈ keepSet ((π • ·) '' O) (π • k) := by
  obtain ⟨B, b, w', hm, hd, rfl⟩ := h
  refine ⟨B.map π.toEmbedding, π • b, π • w', ⟨_, hm, rfl⟩, ?_, rfl⟩
  rw [supp_smul]
  exact (Finset.disjoint_map _).2 hd

theorem proof_keepSet_equivariant (π : FinPerm 𝔸) (O : Set (Res 𝔸 (A × W))) (k : Kn 𝔸) :
    (π • ·) '' keepSet O k = keepSet ((π • ·) '' O) (π • k) := by
  ext o
  constructor
  · rintro ⟨o', ho', rfl⟩
    exact proof_keepSet_smul π ho'
  · intro ho
    refine ⟨π⁻¹ • o, ?_, smul_inv_smul π o⟩
    have := proof_keepSet_smul π⁻¹ ho
    rwa [Set.image_image, inv_smul_smul, show (fun x : Res 𝔸 (A × W) => π⁻¹ • π • x) = id from
      funext fun x => inv_smul_smul π x, Set.image_id] at this

theorem proof_takeKSet_smul (π : FinPerm 𝔸) {𝓟 : Fam 𝔸 A W} {w : W} {K : Finset 𝔸}
    {o : Res 𝔸 (A × (W × Kn 𝔸))} (h : o ∈ takeKSet 𝓟 w K) :
    π • o ∈ takeKSet (π • 𝓟) (π • w) (K.map π.toEmbedding) := by
  obtain ⟨a, p, wp, hp, hj, hd, rfl⟩ := h
  have e : supp (π • a, π • p) \ (K.map π.toEmbedding ∪ supp (π • 𝓟)) =
      (supp (a, p) \ (K ∪ supp 𝓟)).map π.toEmbedding := by
    rw [show (π • a, π • p) = π • (a, p) from rfl, supp_smul, supp_smul, ← Finset.map_union,
      Finset.map_sdiff_perm]
  have e' : K.map π.toEmbedding ∪ supp (π • a, π • p) = (K ∪ supp (a, p)).map π.toEmbedding := by
    rw [show (π • a, π • p) = π • (a, p) from rfl, supp_smul, Finset.map_union]
  refine ⟨π • a, π • p, π • wp, Fam.mem_smul_sat.2 hp, NomSepAlg.join_smul π hj, ?_, ?_⟩
  · rw [e, supp_smul]
    exact (Finset.disjoint_map _).2 hd
  · rw [Res.smul_mk, e, e']
    rfl

theorem proof_giveKSet_smul (π : FinPerm 𝔸) {𝓟 : Fam 𝔸 A W} {w : W} {K : Finset 𝔸}
    {o : Res 𝔸 (A × (W × Kn 𝔸))} (h : o ∈ giveKSet 𝓟 w K) :
    π • o ∈ giveKSet (π • 𝓟) (π • w) (K.map π.toEmbedding) := by
  obtain ⟨a, w', p, hj, hp, rfl⟩ := h
  refine ⟨π • a, π • w', π • p, NomSepAlg.join_smul π hj, Fam.mem_smul_sat.2 hp, ?_⟩
  rw [supp_smul, supp_smul, supp_smul, supp_smul, ← Finset.map_union, ← Finset.map_union,
    ← Finset.map_union, ← Finset.map_sdiff_perm]
  rfl

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_map_map_inv (π : FinPerm 𝔸) (K : Finset 𝔸) :
    (K.map π.toEmbedding).map π⁻¹.toEmbedding = K := by
  have := FinPerm.map_inv_map π⁻¹ K
  rwa [inv_inv] at this

theorem proof_takeKSet_equivariant (π : FinPerm 𝔸) (𝓟 : Fam 𝔸 A W) (w : W) (K : Finset 𝔸) :
    (π • ·) '' takeKSet 𝓟 w K = takeKSet (π • 𝓟) (π • w) (K.map π.toEmbedding) := by
  ext o
  constructor
  · rintro ⟨o', ho', rfl⟩
    exact proof_takeKSet_smul π ho'
  · intro ho
    refine ⟨π⁻¹ • o, ?_, smul_inv_smul π o⟩
    have := proof_takeKSet_smul π⁻¹ ho
    rwa [inv_smul_smul, inv_smul_smul, proof_map_map_inv] at this

theorem proof_giveKSet_equivariant (π : FinPerm 𝔸) (𝓟 : Fam 𝔸 A W) (w : W) (K : Finset 𝔸) :
    (π • ·) '' giveKSet 𝓟 w K = giveKSet (π • 𝓟) (π • w) (K.map π.toEmbedding) := by
  ext o
  constructor
  · rintro ⟨o', ho', rfl⟩
    exact proof_giveKSet_smul π ho'
  · intro ho
    refine ⟨π⁻¹ • o, ?_, smul_inv_smul π o⟩
    have := proof_giveKSet_smul π⁻¹ ho
    rwa [inv_smul_smul, inv_smul_smul, proof_map_map_inv] at this

theorem proof_keepSet_supp {O : Set (Res 𝔸 (A × W))} {k : Kn 𝔸} {s : Finset 𝔸}
    (hO : ∀ o ∈ O, supp (𝔸 := 𝔸) o ⊆ s) {o : Res 𝔸 (A × (W × Kn 𝔸))} (h : o ∈ keepSet O k) :
    supp (𝔸 := 𝔸) o ⊆ s ∪ supp k := by
  obtain ⟨B, b, w', hm, -, rfl⟩ := h
  have h1 := hO _ hm
  intro x hx
  have h1x := @h1 x
  rw [Res.supp_mk] at hx h1x
  simp only [Finset.mem_sdiff, Finset.mem_union, supp_prod] at hx h1x ⊢
  tauto

theorem proof_takeKSet_supp {𝓟 : Fam 𝔸 A W} {w : W} {K : Finset 𝔸} {o : Res 𝔸 (A × (W × Kn 𝔸))}
    (h : o ∈ takeKSet 𝓟 w K) : supp (𝔸 := 𝔸) o ⊆ supp 𝓟 ∪ (supp w ∪ K) := by
  obtain ⟨a, p, wp, hp, hj, hd, rfl⟩ := h
  have h3 := supp_join_subset (𝔸 := 𝔸) hj
  intro x hx
  have h3x := @h3 x
  rw [Res.supp_mk] at hx
  simp only [Finset.mem_sdiff, Finset.mem_union, supp_prod, proof_supp_kn_some] at hx h3x ⊢
  tauto

theorem proof_giveKSet_supp (hW1 : NomSepAlg.W1 𝔸 W) {𝓟 : Fam 𝔸 A W} {w : W} {K : Finset 𝔸}
    {o : Res 𝔸 (A × (W × Kn 𝔸))} (h : o ∈ giveKSet 𝓟 w K) :
    supp (𝔸 := 𝔸) o ⊆ supp 𝓟 ∪ (supp w ∪ K) := by
  obtain ⟨a, w', p, hj, hp, rfl⟩ := h
  have h3 := hW1 _ _ _ hj
  intro x hx
  rw [Res.supp_mk] at hx
  rw [h3] at hx ⊢
  simp only [Finset.mem_sdiff, Finset.mem_union, supp_prod, proof_supp_kn_some] at hx ⊢
  tauto

theorem proof_takeKSet_rep (hW1 : NomSepAlg.W1 𝔸 W) {𝓟 : Fam 𝔸 A W} {F : Set W} (sF : Finset 𝔸)
    {h g w : W} {K : Finset 𝔸} (hh : h ∈ F) (hj : Join h g w)
    {o : Res 𝔸 (A × (W × Kn 𝔸))} (ho : o ∈ takeKSet 𝓟 w K) :
    ∃ B₁ x₁ h' w₁ K', o = Res.mk B₁ (x₁, (w₁, Kn.some K')) ∧ Disjoint B₁ (supp g) ∧
      Disjoint B₁ (supp 𝓟 ∪ sF) ∧ Join h' g w₁ ∧ h' ∈ star (𝓟.sat x₁) F := by
  have hsupp := proof_takeKSet_supp ho
  obtain ⟨a, p, wp, hp, hjp, hd, rfl⟩ := ho
  have hw := hW1 _ _ _ hj
  obtain ⟨hp', h1, h2⟩ := join_assoc (join_comm hj) hjp
  have hdisj : Disjoint (supp (𝔸 := 𝔸) (a, p) \ (K ∪ supp 𝓟)) (supp 𝓟 ∪ (supp w ∪ K)) := by
    rw [Finset.disjoint_left] at hd ⊢
    intro b hb hb'
    have := @hd b hb
    simp only [Finset.mem_sdiff, Finset.mem_union] at hb hb'
    tauto
  obtain ⟨ρ, hρ, hρd⟩ := exists_fresh_perm _ _ (supp 𝓟 ∪ sF ∪ supp g) hdisj
  have hρh : ρ • h = h := smul_eq_of_fixes_supp fun b hb => hρ b (by simp [hw, hb])
  have hρg : ρ • g = g := smul_eq_of_fixes_supp fun b hb => hρ b (by simp [hw, hb])
  have hρo : ρ • Res.mk (supp (𝔸 := 𝔸) (a, p) \ (K ∪ supp 𝓟))
      (a, (wp, Kn.some (K ∪ supp (a, p)))) = Res.mk _ (a, (wp, Kn.some (K ∪ supp (a, p)))) :=
    smul_eq_of_fixes_supp fun b hb => hρ b (hsupp hb)
  refine ⟨(supp (𝔸 := 𝔸) (a, p) \ (K ∪ supp 𝓟)).map ρ.toEmbedding, ρ • a, ρ • hp', ρ • wp,
    (K ∪ supp (a, p)).map ρ.toEmbedding, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hρo, Res.smul_mk]
    rfl
  · exact hρd.mono_right (by intro b; simp only [Finset.mem_union]; tauto)
  · exact hρd.mono_right Finset.subset_union_left
  · have := NomSepAlg.join_smul ρ h2
    rw [hρg] at this
    exact join_comm this
  · have := NomSepAlg.join_smul ρ h1
    rw [hρh] at this
    exact ⟨ρ • p, h, Fam.smul_mem (fun b hb => hρ b (by simp [hb])) hp, hh, join_comm this⟩

theorem proof_giveKSet_eq {𝓟 : Fam 𝔸 A W} (hd : 𝓟.Determinate) {w w₀ p : W} {e : A} {K : Finset 𝔸}
    (hj : Join w₀ p w) (hp : p ∈ 𝓟.sat e) (hW1 : NomSepAlg.W1 𝔸 W) :
    giveKSet 𝓟 w K = {Res.mk ∅ (e, (w₀, Kn.some (K ∪ supp p)))} := by
  have hs : supp (𝔸 := 𝔸) e \ (supp 𝓟 ∪ supp w ∪ K) = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset, hW1 _ _ _ hj]
    exact (hd.functional.supp_witness hp).trans (by intro b; simp only [Finset.mem_union]; tauto)
  ext o
  constructor
  · rintro ⟨a, w', p', hj', hp', rfl⟩
    obtain ⟨rfl, rfl⟩ := hd hj' hj hp' hp
    obtain rfl : p' = p := join_cancel (join_comm hj') (join_comm hj)
    rw [hs]
    rfl
  · rintro rfl
    exact ⟨e, w₀, p, hj, hp, by rw [hs]⟩

theorem proof_takeKSet_take {𝓟 : Fam 𝔸 A W} {w : W} {K B : Finset 𝔸} {a : A} {wp : W} {k : Kn 𝔸}
    (h : Res.mk B (a, (wp, k)) ∈ takeKSet 𝓟 w K) (hdP : Disjoint B (supp 𝓟))
    (hdw : Disjoint B (supp w)) (hdK : Disjoint B K) : Res.mk ∅ (a, wp) ∈ takeSet 𝓟 w := by
  obtain ⟨a₀, p₀, wp₀, hp, hjp, hd0, heq⟩ := h
  have hN : Disjoint (supp (𝔸 := 𝔸) (a₀, p₀) \ (K ∪ supp 𝓟)) (supp w ∪ supp 𝓟 ∪ K) := by
    rw [Finset.disjoint_left] at hd0 ⊢
    intro b hb hb'
    have := @hd0 b hb
    simp only [Finset.mem_sdiff, Finset.mem_union] at hb hb'
    tauto
  have hB : Disjoint B (supp w ∪ supp 𝓟 ∪ K) :=
    Finset.disjoint_union_right.2 ⟨Finset.disjoint_union_right.2 ⟨hdw, hdP⟩, hdK⟩
  obtain ⟨π, hπ, hF, -, -⟩ := Res.exists_perm_of_mk_eq heq.symm _ hN hB
  have hb : π • a₀ = a := congrArg Prod.fst hπ
  have hw' : π • wp₀ = wp := congrArg (fun x => x.2.1) hπ
  have hπw : π • w = w := smul_eq_of_fixes_supp fun n hn => hF n (by simp [hn])
  have hj' := NomSepAlg.join_smul π hjp
  rw [hπw, hw'] at hj'
  refine ⟨a, π • p₀, wp, ?_, hj', rfl⟩
  rw [← hb]
  exact Fam.smul_mem (fun n hn => hF n (by simp [hn])) hp

end Sets

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}

theorem proof_withKnown_equivariant (h₀ : M.Equivariant) : (M.withKnown El).Equivariant := by
  rintro π ⟨k, v⟩ ⟨w, kn⟩
  cases k with
  | inl k =>
    show (M.step (π • ⟨k, v⟩) (π • w)).map (fun O => keepSet O (π • kn)) =
      ((M.step ⟨k, v⟩ w).map fun O => keepSet O kn).map fun O => (π • ·) '' O
    rw [h₀ π ⟨k, v⟩ w, Option.map_map, Option.map_map]
    congr 1
    funext O
    exact (proof_keepSet_equivariant π O kn).symm
  | inr k =>
    cases k with
    | take s =>
      cases kn with
      | none => rfl
      | some K => exact congrArg some (proof_takeKSet_equivariant (A := El s) π v w K).symm
    | give s =>
      cases kn with
      | none => rfl
      | some K =>
        have h1 := orFault_image (π • ·) (giveKSet (A := El s) v w K)
        have h2 := proof_giveKSet_equivariant (A := El s) π v w K
        exact (congrArg orFault h2).symm.trans h1

theorem proof_withKnown_noInvent (h₀ : M.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) :
    (M.withKnown El).NoInvent := by
  rintro ⟨k, v⟩ ⟨w, kn⟩ O hstep o ho
  rw [ActSig.supp_act]
  cases k with
  | inl k =>
    obtain ⟨O₀, hO₀, rfl⟩ := Option.map_eq_some_iff.1 hstep
    have hv : ∀ o ∈ O₀, supp (𝔸 := 𝔸) o ⊆ supp (𝔸 := 𝔸) (X := S.Arg k) v ∪ supp w := fun o ho => by
      have := h₀ ⟨k, v⟩ w O₀ hO₀ o ho
      rwa [ActSig.supp_act] at this
    have h1 := proof_keepSet_supp hv ho
    show supp (𝔸 := 𝔸) o ⊆ supp (𝔸 := 𝔸) (X := S.Arg k) v ∪ supp (w, kn)
    rw [supp_prod]
    intro x hx
    have := h1 hx
    simp only [Finset.mem_union] at this ⊢
    tauto
  | inr k =>
    cases k with
    | take s =>
      cases kn with
      | none => cases hstep
      | some K =>
        obtain rfl : takeKSet (A := El s) v w K = O := Option.some.inj hstep
        rw [proof_supp_knownState]
        exact proof_takeKSet_supp (A := El s) ho
    | give s =>
      cases kn with
      | none => cases hstep
      | some K =>
        obtain rfl : giveKSet (A := El s) v w K = O := orFault_eq_some hstep
        rw [proof_supp_knownState]
        exact proof_giveKSet_supp (A := El s) hW1 ho

section Rules

omit [Infinite 𝔸] in
theorem proof_supports_knPost {X : Type u} [Nominal 𝔸 X] {Q : Set (X × W)} {sQ : Finset 𝔸}
    (hQ : Supports (↑sQ : Set 𝔸) Q) : Supports (↑sQ : Set 𝔸) (knPost (𝔸 := 𝔸) Q) := by
  refine supports_set fun π hπ q hq => ⟨Supports.smul_mem hQ hπ hq.1, ?_⟩
  obtain ⟨K, e⟩ := hq.2
  exact ⟨K.map π.toEmbedding, by show π • q.2.2 = _; rw [e]; rfl⟩

theorem proof_supp_knownNone (g : W) : supp (𝔸 := 𝔸) (g, (Kn.none : Kn 𝔸)) = supp g := by
  rw [supp_prod, proof_supp_kn_none, Finset.union_empty]

theorem proof_triple_takeK (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} (𝓟 : Fam 𝔸 (El s) W) {F : Set W}
    {sF : Finset 𝔸} (hF : Supports (↑sF : Set 𝔸) F) :
    (M.withKnown El).Triple
      (Tree.op (R := (knownSig 𝔸 S El W).R)
        (ActSig.Act.mk (S := knownSig 𝔸 S El W) (.inr (.take s)) 𝓟))
      (kn F) (knPost (inhalePost 𝓟 F)) := by
  refine Machine.Triple.op ?_
  rintro ⟨h₀, k⟩ ⟨hP, K, rfl⟩ ⟨g₀, kg⟩ ⟨w₀, kw⟩ hj
  obtain ⟨hj', hg, hw⟩ := proof_known_join_some.1 hj
  dsimp only at hj' hg hw
  subst hg hw
  refine ⟨takeKSet (A := El s) 𝓟 w₀ K, rfl, fun o ho => ?_⟩
  obtain ⟨B₁, x₁, h', w₁, K', rfl, hdg, hdQ, hj₁, hmem⟩ := proof_takeKSet_rep hW1 sF hP hj' ho
  refine ⟨B₁, x₁, (h', Kn.some K'), (w₁, Kn.some K'), rfl, ?_,
    ⟨_, proof_supports_knPost (supports_inhalePost 𝓟 hF), hdQ⟩, proof_known_join_some.2 ⟨hj₁, rfl, rfl⟩,
    hmem, K', rfl⟩
  rw [proof_supp_knownNone]
  exact hdg

theorem proof_triple_giveK (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hd : 𝓟.Determinate) (e : El s) {F : Set W} {sF : Finset 𝔸}
    (hF : Supports (↑sF : Set 𝔸) F) :
    (M.withKnown El).TripleTotal
      (Tree.op (R := (knownSig 𝔸 S El W).R)
        (ActSig.Act.mk (S := knownSig 𝔸 S El W) (.inr (.give s)) 𝓟))
      (kn (star (𝓟.sat e) F)) (knPost {q : El s × W | q.2 ∈ F ∧ q.1 = e}) := by
  have hQ : Supports (↑(sF ∪ supp e) : Set 𝔸) {q : El s × W | q.2 ∈ F ∧ q.1 = e} := by
    refine supports_set fun π hπ q hq => ⟨Supports.smul_mem hF (fun b hb => hπ b (by
      simp [Finset.mem_coe.1 hb])) hq.1, ?_⟩
    show π • q.1 = e
    rw [hq.2]
    exact smul_eq_of_fixes_supp fun b hb => hπ b (by simp [hb])
  refine Machine.TripleTotal.op ?_
  rintro ⟨h₀, k⟩ ⟨hP, K, rfl⟩ ⟨g₀, kg⟩ ⟨w₀, kw⟩ hj
  obtain ⟨hj', hg, hw⟩ := proof_known_join_some.1 hj
  dsimp only at hj' hg hw
  subst hg hw
  obtain ⟨p, f, hp, hf, hjpf⟩ := hP
  obtain ⟨fg, h1, h2⟩ := join_assoc hjpf hj'
  have hset := proof_giveKSet_eq (K := K) hd (join_comm h2) hp hW1
  refine ⟨{Res.mk ∅ (e, (fg, Kn.some (K ∪ supp p)))}, ?_, Set.singleton_ne_empty _, ?_⟩
  · show orFault (giveKSet (A := El s) 𝓟 w₀ K) = _
    rw [hset, orFault_singleton]
    rfl
  · rintro o rfl
    exact ⟨∅, e, (f, Kn.some (K ∪ supp p)), (fg, Kn.some (K ∪ supp p)), rfl,
      Finset.disjoint_empty_left _, ⟨_, proof_supports_knPost hQ, Finset.disjoint_empty_left _⟩,
      proof_known_join_some.2 ⟨h1, rfl, rfl⟩, ⟨hf, rfl⟩, _, rfl⟩

theorem Triple.proof_withKnown {a : S.Act} {P : Set W} {Q : Set (S.Ret a.kind × W)} {sQ : Finset 𝔸}
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hT : M.Triple (Tree.op a) P Q) :
    (M.withKnown El).Triple
      (Tree.op (R := (knownSig 𝔸 S El W).R)
        (ActSig.Act.mk (S := knownSig 𝔸 S El W) (.inl a.kind) a.arg))
      (kn P) (knPost Q) := by
  refine Machine.Triple.op ?_
  rintro ⟨h₀, k⟩ ⟨hP, K, rfl⟩ ⟨g₀, kg⟩ ⟨w₀, kw⟩ hj
  obtain ⟨hj', hg, hw⟩ := proof_known_join_some.1 hj
  dsimp only at hj' hg hw
  subst hg hw
  obtain ⟨O, hstep, -⟩ := hT.of_op h₀ hP g₀ w₀ hj'
  refine ⟨keepSet (A := S.Ret a.kind) O (Kn.some K), ?_, ?_⟩
  · exact congrArg (Option.map fun O => keepSet (A := S.Ret a.kind) O (Kn.some K)) hstep
  · rintro o ⟨B, b, w', hm, hdK, rfl⟩
    rw [proof_supp_kn_some] at hdK
    have hm' : Res.mk (B ∩ supp (b, w')) (b, w') ∈ O := by rw [Res.mk_inter_supp]; exact hm
    have hdis : Disjoint (B ∩ supp (b, w')) (supp (Res.mk (B ∩ supp (b, w')) (b, w')) ∪ K) := by
      rw [Res.supp_mk, Finset.disjoint_left]
      intro c hc hc'
      rw [Finset.mem_union, Finset.mem_sdiff] at hc'
      rcases hc' with hc' | hc'
      · exact hc'.2 hc
      · exact Finset.disjoint_left.1 hdK (Finset.mem_inter.1 hc).1 hc'
    obtain ⟨ρ, hρ, hρd⟩ := exists_fresh_perm _ _ (supp g₀ ∪ sQ ∪ supp a ∪ supp w₀) hdis
    have hρo : ρ • Res.mk (B ∩ supp (b, w')) (b, w') = Res.mk (B ∩ supp (b, w')) (b, w') :=
      smul_eq_of_fixes_supp fun c hc => hρ c (Finset.mem_union_left _ hc)
    have hrep : Res.mk ((B ∩ supp (b, w')).map ρ.toEmbedding) (ρ • b, ρ • w') ∈ O := by
      have : Res.mk ((B ∩ supp (b, w')).map ρ.toEmbedding) (ρ • b, ρ • w') =
          ρ • Res.mk (B ∩ supp (b, w')) (b, w') := by rw [Res.smul_mk]; rfl
      rw [this, hρo]
      exact hm'
    have hex : M.Exits (Tree.op a) w₀ ((B ∩ supp (b, w')).map ρ.toEmbedding) (ρ • b)
        (ρ • w') := by
      refine exits_op_iff.2 ⟨O, hstep, hrep, ?_, ?_, ?_⟩
      · rw [show ((ρ • b, ρ • w') : S.Ret a.kind × W) = ρ • (b, w') from rfl, supp_smul]
        exact Finset.map_subset_map.2 Finset.inter_subset_right
      · exact hρd.mono_right (by intro c; simp only [Finset.mem_union]; tauto)
      · exact hρd.mono_right (by intro c; simp only [Finset.mem_union]; tauto)
    obtain ⟨h₁, hj₁, hmem⟩ := hT.exits hQ hP hj' hex
      (hρd.mono_right (by intro c; simp only [Finset.mem_union]; tauto))
    have hρK : ρ • (Kn.some K : Kn 𝔸) = Kn.some K :=
      Kn.supports_some K ρ fun c hc => hρ c (Finset.mem_union_right _ (Finset.mem_coe.1 hc))
    refine ⟨(B ∩ supp (b, w')).map ρ.toEmbedding, ρ • b, (h₁, Kn.some K), (ρ • w', Kn.some K),
      ?_, ?_, ⟨sQ, proof_supports_knPost hQ, hρd.mono_right (by
        intro c; simp only [Finset.mem_union]; tauto)⟩, proof_known_join_some.2 ⟨hj₁, rfl, rfl⟩,
      hmem, K, rfl⟩
    · have e1 : Res.mk B (b, (w', Kn.some K)) =
          Res.mk (B ∩ supp (b, w')) (b, (w', Kn.some K)) := by
        refine Res.mk_congr fun c hc => ?_
        rw [supp_prod, proof_supp_knownState] at hc
        have hcK : c ∈ B → c ∉ K := fun h1 h2 => Finset.disjoint_left.1 hdK h1 h2
        simp only [Finset.mem_union, Finset.mem_inter, supp_prod] at hc ⊢
        tauto
      have e2 : ρ • Res.mk (B ∩ supp (b, w')) (b, (w', Kn.some K)) =
          Res.mk (B ∩ supp (b, w')) (b, (w', Kn.some K)) := by
        refine smul_eq_of_fixes_supp fun c hc => hρ c ?_
        rw [Res.supp_mk, supp_prod, proof_supp_knownState] at hc
        rw [Res.supp_mk]
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, supp_prod] at hc ⊢
        tauto
      refine e1.trans (e2.symm.trans ?_)
      show Res.mk _ (ρ • b, (ρ • w', ρ • (Kn.some K : Kn 𝔸))) = _
      rw [hρK]
      rfl
    · rw [proof_supp_knownNone]
      exact hρd.mono_right (by intro c; simp only [Finset.mem_union]; tauto)

end Rules

end Machine

end SSA
