module

public import Silmaril.SSA.Krishnaswami.Par.Sub.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Sub.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace StInv

variable {𝔸 : Type*} {W : Type*} [NomSepAlg 𝔸 W] (G : StInv 𝔸 W)

variable [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_res_val {B : Type*} [Nominal 𝔸 B] {Bs Bs' : Finset 𝔸} {b b' : B} {x x' : G.St} :
    Res.mk Bs (b, x) = Res.mk Bs' (b', x') ↔ Res.mk Bs (b, x.1) = Res.mk Bs' (b', x'.1) := by
  rw [Res.mk_eq_mk, Res.mk_eq_mk]
  constructor
  · rintro ⟨π, h1, h2⟩
    have h1' : (π • b, π • x) = (b', x') := h1
    refine ⟨π, ?_, fun a ha => h2 a (by rw [G.supp_pair]; exact ha)⟩
    show (π • b, π • x.1) = (b', x'.1)
    rw [← (Prod.mk.inj h1').1, ← (Prod.mk.inj h1').2]
    rfl
  · rintro ⟨π, h1, h2⟩
    have h1' : (π • b, π • x.1) = (b', x'.1) := h1
    refine ⟨π, ?_, fun a ha => h2 a (by rw [← G.supp_pair]; exact ha)⟩
    show (π • b, π • x) = (b', x')
    exact Prod.ext (Prod.mk.inj h1').1 (Subtype.ext (Prod.mk.inj h1').2)

end StInv

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {X : Type u} [Nominal 𝔸 X]

theorem proof_mem_subSet {G : StInv 𝔸 W} {B : Type u} [Nominal 𝔸 B] {O : Set (Res 𝔸 (B × W))}
    {Bs : Finset 𝔸} {b : B} {x : G.St} :
    Res.mk Bs (b, x) ∈ subSet G O ↔ Res.mk Bs (b, x.1) ∈ O := by
  constructor
  · rintro ⟨Bs', b', x', e, hm⟩
    rwa [G.proof_res_val.1 e]
  · exact fun h => ⟨Bs, b, x, rfl, h⟩

theorem proof_smul_subSet (G : StInv 𝔸 W) {B : Type u} [Nominal 𝔸 B] (π : FinPerm 𝔸)
    (O : Set (Res 𝔸 (B × W))) :
    subSet G ((π • ·) '' O) = (π • ·) '' subSet G O := by
  ext o
  constructor
  · rintro ⟨Bs, b, x, rfl, o₀, ho₀, e⟩
    refine ⟨π⁻¹ • Res.mk Bs (b, x), ?_, smul_inv_smul π _⟩
    refine ⟨Bs.map π⁻¹.toEmbedding, π⁻¹ • b, π⁻¹ • x, rfl, ?_⟩
    have : Res.mk (Bs.map π⁻¹.toEmbedding) (π⁻¹ • b, (π⁻¹ • x).1) = o₀ := by
      show π⁻¹ • Res.mk Bs (b, x.1) = o₀
      rw [← e, inv_smul_smul]
    rwa [this]
  · rintro ⟨_, ⟨Bs, b, x, rfl, hm⟩, rfl⟩
    exact ⟨Bs.map π.toEmbedding, π • b, π • x, rfl, ⟨_, hm, rfl⟩⟩

variable {M : Machine 𝔸 S W} {G : StInv 𝔸 W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem proof_sub_step_eq {a : S.Act} {x : G.St} {O : Set (Res 𝔸 (S.Ret a.kind × G.St))}
    (h : (M.sub G).step a x = some O) : ∃ O₀, M.step a x.1 = some O₀ ∧ O = subSet G O₀ := by
  change (M.step a x.1).map (subSet G) = some O at h
  cases e : M.step a x.1 with
  | none => rw [e] at h; cases h
  | some O₀ =>
    rw [e] at h
    exact ⟨O₀, rfl, (Option.some.inj h).symm⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem proof_sub_step_ne_none {a : S.Act} {x : G.St} :
    (M.sub G).step a x ≠ none ↔ M.step a x.1 ≠ none := by
  change (M.step a x.1).map (subSet G) ≠ none ↔ _
  cases M.step a x.1 <;> simp

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem proof_sub_step_some {a : S.Act} {x : G.St} {O₀ : Set (Res 𝔸 (S.Ret a.kind × W))}
    (h : M.step a x.1 = some O₀) : (M.sub G).step a x = some (subSet G O₀) := by
  change (M.step a x.1).map (subSet G) = _
  rw [h]
  rfl

theorem proof_sub_step_ne_empty (hK : M.Keeps G) {a : S.Act} {x : G.St}
    (h : M.step a x.1 ≠ some ∅) : (M.sub G).step a x ≠ some ∅ := by
  intro h'
  obtain ⟨O₀, hstep, hO⟩ := proof_sub_step_eq h'
  have hne : O₀ ≠ ∅ := fun e => h (by rw [hstep, e])
  obtain ⟨o, ho⟩ := Set.nonempty_iff_ne_empty.2 hne
  obtain ⟨B, ⟨b, w'⟩, rfl, hd⟩ := Res.exists_rep_disjoint o (supp a ∪ supp x.1)
  rw [← Res.mk_inter_supp] at ho
  have hd' : Disjoint (B ∩ supp (b, w')) (supp a ∪ supp x.1) :=
    hd.mono_left Finset.inter_subset_left
  rw [Finset.disjoint_union_right] at hd'
  have hin : w' ∈ G.carrier :=
    hK a x.1 O₀ _ b w' x.2 hstep ho Finset.inter_subset_right hd'.1 hd'.2
  let x' : G.St := ⟨w', hin⟩
  have hm : Res.mk (B ∩ supp (b, w')) (b, x') ∈ subSet G O₀ := proof_mem_subSet.2 ho
  rw [← hO] at hm
  exact hm

theorem proof_sub_noInvent (hI : M.NoInvent) : (M.sub G).NoInvent := by
  intro a x O hstep o ho
  obtain ⟨O₀, hstep₀, rfl⟩ := proof_sub_step_eq hstep
  obtain ⟨Bs, b, x', rfl, hm⟩ := ho
  have h1 := hI a x.1 O₀ hstep₀ _ hm
  rw [Res.supp_mk] at h1 ⊢
  rw [G.supp_pair, G.supp_val]
  exact h1

theorem proof_sub_equivariant (hE : M.Equivariant) : (M.sub G).Equivariant := by
  intro π a x
  change (M.step (π • a) (π • x.1)).map (subSet G) =
    ((M.step a x.1).map (subSet G)).map fun O => (π • ·) '' O
  rw [hE π a x.1]
  cases M.step a x.1 with
  | none => rfl
  | some O => exact congrArg some (proof_smul_subSet G π O)

theorem LocalAct.proof_sub (hW1 : NomSepAlg.W1 𝔸 W) (hK : M.Keeps G) {a : S.Act}
    (ha : M.LocalAct a) : (M.sub G).LocalAct a where
  safe := fun h0 hj => proof_sub_step_ne_none.2 (ha.safe (proof_sub_step_ne_none.1 h0) hj)
  frame := by
    intro h g w O Bs b w' h0 hj hstep hmem hsub hda hdw
    obtain ⟨O₀, hstep₀, rfl⟩ := proof_sub_step_eq hstep
    obtain ⟨h', hj'⟩ := ha.frame (proof_sub_step_ne_none.1 h0) hj hstep₀ (proof_mem_subSet.1 hmem)
      (by rw [← G.supp_pair]; exact hsub) hda (by rw [← G.supp_val]; exact hdw)
    exact ⟨⟨h', G.down hj' w'.2⟩, hj'⟩
  move := by
    intro h g w O Bs b w' h' g₂ w₂ h0 hj hstep hmem hsub hda hdw hj' hj₂ hd
    obtain ⟨O₀, hstep₀, rfl⟩ := proof_sub_step_eq hstep
    have hsub₀ : Bs ⊆ supp (b, w'.1) := by rw [← G.supp_pair]; exact hsub
    have hdw₀ : Disjoint Bs (supp w.1) := by rw [← G.supp_val]; exact hdw
    obtain ⟨w₂', O₂, hj₂', hstep₂, hmem₂⟩ := ha.move (proof_sub_step_ne_none.1 h0) hj hstep₀
      (proof_mem_subSet.1 hmem) hsub₀ hda hdw₀ hj' hj₂ (by rw [← G.supp_val]; exact hd)
    have hwg : supp w.1 = supp h.1 ∪ supp g.1 := hW1 _ _ _ hj
    have hw'g : supp w'.1 = supp h'.1 ∪ supp g.1 := hW1 _ _ _ hj'
    have hw₂ : supp w₂.1 = supp h.1 ∪ supp g₂.1 := hW1 _ _ _ hj₂
    have hw₂' : supp w₂' = supp h'.1 ∪ supp g₂.1 := hW1 _ _ _ hj₂'
    have hdg : Disjoint Bs (supp g.1) := hdw₀.mono_right (by rw [hwg]; exact Finset.subset_union_right)
    have hsub₂ : Bs ⊆ supp (b, w₂') := by
      intro n hn
      have h1 := hsub₀ hn
      rw [supp_prod, hw'g] at h1
      rw [supp_prod, hw₂']
      simp only [Finset.mem_union] at h1 ⊢
      rcases h1 with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact (Finset.disjoint_left.1 hdg hn h1).elim
    have hdw₂ : Disjoint Bs (supp w₂.1) := by
      rw [hw₂, Finset.disjoint_union_right]
      exact ⟨hdw₀.mono_right (by rw [hwg]; exact Finset.subset_union_left),
        by rw [← G.supp_val]; exact hd⟩
    have hin : w₂' ∈ G.carrier := hK a w₂.1 O₂ Bs b w₂' w₂.2 hstep₂ hmem₂ hsub₂ hda hdw₂
    exact ⟨⟨w₂', hin⟩, subSet G O₂, hj₂', proof_sub_step_some hstep₂, proof_mem_subSet.2 hmem₂⟩

theorem Step.proof_of_sub {c c' : Tree S.R X} {x x' : G.St} {B : Finset 𝔸}
    (h : (M.sub G).Step c x B c' x') : M.Step c x.1 B c' x'.1 := by
  obtain ⟨a, κ, O, b, rfl, hstep, hmem, hsub, hav, hdw, rfl⟩ := h
  obtain ⟨O₀, hstep₀, rfl⟩ := proof_sub_step_eq hstep
  exact ⟨a, κ, O₀, b, rfl, hstep₀, proof_mem_subSet.1 hmem, by rw [← G.supp_pair]; exact hsub, hav,
    by rw [← G.supp_val]; exact hdw, rfl⟩

theorem Step.proof_sub (hK : M.Keeps G) {c c' : Tree S.R X} {x : G.St} {w' : W} {B : Finset 𝔸}
    (h : M.Step c x.1 B c' w') : ∃ x' : G.St, x'.1 = w' ∧ (M.sub G).Step c x B c' x' := by
  obtain ⟨a, κ, O, b, rfl, hstep, hmem, hsub, hav, hdw, rfl⟩ := h
  have hda : Disjoint B (supp a) := by
    obtain ⟨s, hs, hds⟩ := hav
    exact hds.mono_right (supp_subset (Tree.supports_node_act hs))
  have hin : w' ∈ G.carrier := hK a x.1 O B b w' x.2 hstep hmem hsub hda hdw
  let x' : G.St := ⟨w', hin⟩
  have hmem' : Res.mk B (b, x') ∈ subSet G O := proof_mem_subSet.2 hmem
  have hsub' : B ⊆ supp (b, x') := by rw [G.supp_pair]; exact hsub
  exact ⟨x', rfl, a, κ, subSet G O, b, rfl, proof_sub_step_some hstep, hmem', hsub', hav,
    by rw [G.supp_val]; exact hdw, rfl⟩

theorem LocalAct.proof_triple (hW1 : NomSepAlg.W1 𝔸 W) {a : S.Act} (ha : M.LocalAct a) {P : Set W}
    {Q : Set (S.R a × W)} {sQ : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q)
    (H : ∀ h ∈ P, M.step a h ≠ none ∧
      ∀ (O : Set (Res 𝔸 (S.Ret a.kind × W))) (B : Finset 𝔸) (b : S.Ret a.kind) (h' : W),
        M.step a h = some O → Res.mk B (b, h') ∈ O → B ⊆ supp (b, h') → Disjoint B (supp a) →
        Disjoint B (supp h) → (b, h') ∈ Q) : M.Triple (Tree.op a) P Q := by
  refine Triple.op fun h hh g w hj => ?_
  obtain ⟨h0, Hh⟩ := H h hh
  cases hstep : M.step a w with
  | none => exact (ha.safe h0 hj hstep).elim
  | some O =>
    refine ⟨O, rfl, fun o ho => ?_⟩
    obtain ⟨B₀, ⟨b, w'⟩, rfl, hd⟩ := Res.exists_rep_disjoint o (supp a ∪ supp w ∪ sQ)
    rw [← Res.mk_inter_supp] at ho ⊢
    have hd' : Disjoint (B₀ ∩ supp (b, w')) (supp a ∪ supp w ∪ sQ) :=
      hd.mono_left Finset.inter_subset_left
    rw [Finset.disjoint_union_right, Finset.disjoint_union_right] at hd'
    obtain ⟨⟨hda, hdw⟩, hdQ⟩ := hd'
    have hwg : supp w = supp h ∪ supp g := hW1 _ _ _ hj
    have hdg : Disjoint (B₀ ∩ supp (b, w')) (supp g) :=
      hdw.mono_right (by rw [hwg]; exact Finset.subset_union_right)
    have hdh : Disjoint (B₀ ∩ supp (b, w')) (supp h) :=
      hdw.mono_right (by rw [hwg]; exact Finset.subset_union_left)
    obtain ⟨h', hj'⟩ := ha.frame h0 hj hstep ho Finset.inter_subset_right hda hdw
    obtain ⟨w₂', O₂, hj₂', hstep₂, hmem₂⟩ := ha.move h0 hj hstep ho Finset.inter_subset_right
      hda hdw hj' (join_emp h)
      (by rw [NomSepAlg.supp_emp]; exact Finset.disjoint_empty_right _)
    obtain rfl : h' = w₂' := join_func (join_emp h') hj₂'
    rw [← Res.mk_inter_supp] at hmem₂
    exact ⟨_, b, h', w', rfl, hdg, ⟨sQ, hQ, hdQ⟩, hj',
      Hh O₂ _ b h' hstep₂ hmem₂ Finset.inter_subset_right
        (hda.mono_left Finset.inter_subset_left) (hdh.mono_left Finset.inter_subset_left)⟩

theorem Sched.proof_sub_step (𝒮 : M.Sched) (G : StInv 𝔸 W) (x : G.St) :
    (M.sub G).step 𝒮.ch x = some {o | o = Res.mk ∅ (𝒮.l, x) ∨ o = Res.mk ∅ (𝒮.r, x)} := by
  rw [proof_sub_step_some (𝒮.step_eq x.1)]
  congr 1
  ext o
  constructor
  · rintro ⟨Bs, b, x', rfl, e | e⟩
    · exact Or.inl (G.proof_res_val.2 e)
    · exact Or.inr (G.proof_res_val.2 e)
  · rintro (rfl | rfl)
    · exact ⟨∅, 𝒮.l, x, rfl, Or.inl rfl⟩
    · exact ⟨∅, 𝒮.r, x, rfl, Or.inr rfl⟩

end Machine

end SSA
