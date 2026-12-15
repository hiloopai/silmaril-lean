module

public import Silmaril.SSA.Krishnaswami.Run.Rounds.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/IterAgree.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom

open scoped Pointwise

theorem proof_sumPost_mono {X Y W : Type*} (Q : Set (Y × W)) {I I' : Set (X × W)} (h : I ⊆ I') :
    sumPost Q I ⊆ sumPost Q I' := by
  rintro ⟨z, w⟩ hp
  cases z with
  | inl y => exact hp
  | inr x => exact h hp

theorem proof_supports_sumPost {𝔸 : Type*} {X Y W : Type*} [MulAction (FinPerm 𝔸) X]
    [MulAction (FinPerm 𝔸) Y] [MulAction (FinPerm 𝔸) W] {sQ sI : Finset 𝔸} [DecidableEq 𝔸]
    {Q : Set (Y × W)} {I : Set (X × W)} (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hI : Supports (↑sI : Set 𝔸) I) : Supports (↑(sQ ∪ sI) : Set 𝔸) (sumPost Q I) := by
  rw [Finset.coe_union]
  refine supports_set fun π hπ p hp => ?_
  obtain ⟨z, h⟩ := p
  cases z with
  | inl y => exact Supports.smul_mem hQ (fun a ha => hπ a (Or.inl ha)) (show (y, h) ∈ Q from hp)
  | inr x => exact Supports.smul_mem hI (fun a ha => hπ a (Or.inr ha)) (show (x, h) ∈ I from hp)

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

theorem Triple.proof_intro (hE : M.Equivariant) {e : Tree S.R Z} {P : Set W}
    {Q : Set (Z × W)} {sQ : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q) (D₀ : Finset 𝔸)
    (H : ∀ h ∈ P, ∀ g w, SepAlg.Join h g w → ¬ M.Faults e w ∧
      ∀ B z w', M.Exits e w B z w' → Disjoint B (supp g ∪ sQ ∪ D₀) →
        ∃ h₁, SepAlg.Join h₁ g w' ∧ (z, h₁) ∈ Q) : M.Triple e P Q := by
  intro h hh g w hj
  obtain ⟨hnf, hex⟩ := H h hh g w hj
  refine ⟨hnf, fun B x w' hx => ?_⟩
  obtain ⟨B₁, x₁, w₁, hx₁, heq, hdis⟩ := hx.exists_rep_disjoint hE (supp g ∪ sQ ∪ D₀)
  obtain ⟨h₁, hj₁, hm⟩ := hex B₁ x₁ w₁ hx₁ hdis
  exact ⟨B₁, x₁, h₁, w₁, heq,
    hdis.mono_right (Finset.subset_union_left.trans Finset.subset_union_left),
    ⟨sQ, hQ, hdis.mono_right (Finset.subset_union_right.trans Finset.subset_union_left)⟩,
    hj₁, hm⟩

theorem Triple.proof_conseq (hE : M.Equivariant) {e : Tree S.R Z} {P P' : Set W}
    {Q Q' : Set (Z × W)} {sQ sQ' : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hQ' : Supports (↑sQ' : Set 𝔸) Q') (hT : M.Triple e P Q) (hP : P' ⊆ P) (hQQ : Q ⊆ Q') :
    M.Triple e P' Q' := by
  refine Triple.proof_intro hE hQ' sQ fun h hh g w hj => ⟨(hT h (hP hh) g w hj).1, ?_⟩
  intro B z w' hex hdis
  obtain ⟨h₁, hj₁, hm⟩ := hT.exits hQ (hP hh) hj hex (hdis.mono_right (by
    intro a; simp only [Finset.mem_union]; tauto))
  exact ⟨h₁, hj₁, hQQ hm⟩

theorem Agree.proof_exit (hE : M.Equivariant) {e e' : Tree S.R Z} {P : Set W}
    (hA : M.Agree e e' P) {h g w : W} (hh : h ∈ P) (hj : SepAlg.Join h g w)
    (hnf : ¬ M.Faults e w) {B : Finset 𝔸} {z : Z} {w' : W} (hex : M.Exits e w B z w')
    (D : Finset 𝔸) :
    ∃ B₁ z₁ w₁, M.Exits e' w B₁ z₁ w₁ ∧ Res.mk B (z, w') = Res.mk B₁ (z₁, w₁) ∧
      Disjoint B₁ D := by
  obtain ⟨B₀, z₀, w₀, hx₀, heq⟩ :=
    (((out_eq_iff.1 (hA h hh g w hj)).2 hnf).1 _).1 ⟨B, z, w', hex, rfl⟩
  obtain ⟨B₁, z₁, w₁, hx₁, heq₁, hdis⟩ := hx₀.exists_rep_disjoint hE D
  exact ⟨B₁, z₁, w₁, hx₁, heq.trans heq₁, hdis⟩

section Dagger

variable {c c' : X → Tree S.R (Y ⊕ X)} {Q : Set (Y × W)} {I : Set (X × W)}
  {sc sc' sQ sQI D : Finset 𝔸} {g : W}

theorem RExits.proof_agree (hE : M.Equivariant) (hI : M.NoInvent)
    (hcs' : FunSupports (↑sc' : Set 𝔸) c') (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c x) {h | (x, h) ∈ I} (sumPost Q I))
    (hcc : ∀ x, M.Agree (c x) (c' x) {h | (x, h) ∈ I}) (hD : supp g ∪ sQI ∪ sc' ⊆ D)
    {e : Tree S.R (Y ⊕ X)} {w w' : W} {B : Finset 𝔸} {y : Y} (h : M.RExits c D e w B y w') :
    ∀ x, e = c x → (∃ h, SepAlg.Join h g w ∧ (x, h) ∈ I) →
      M.ExitsTo (Tree.dagger c' x) w (Res.mk B (y, w')) := by
  have hd' := hcs'.resume
  have hDg : supp g ∪ sQI ⊆ D := Finset.subset_union_left.trans hD
  have hDc : sc' ⊆ D := Finset.subset_union_right.trans hD
  have key : ∀ {x : X} {w : W} {B : Finset 𝔸} {z : Y ⊕ X} {w₁ : W} {B₂ : Finset 𝔸} {y₂ : Y}
      {w₂ : W}, (∃ h, SepAlg.Join h g w ∧ (x, h) ∈ I) → M.Exits (c x) w B z w₁ → Disjoint B D →
      M.Exits (Sum.elim Tree.ret (Tree.dagger c') z) w₁ B₂ y₂ w₂ →
      M.ExitsTo (Tree.dagger c' x) w (Res.mk (B ∪ B₂) (y₂, w₂)) := by
    rintro x w B z w₁ B₂ y₂ w₂ ⟨h₀, hj, hm⟩ hex hB hex₂
    have hm' : h₀ ∈ {h | (x, h) ∈ I} := hm
    obtain ⟨B₁, z₁, w₁', hx₁, heq, hdis₁⟩ :=
      (hcc x).proof_exit hE hm' hj (hc x h₀ hm' g w hj).1 hex D
    obtain ⟨B'', y'', w''', h3, heq3⟩ :=
      hex₂.transport hE hI hd' heq (hB.mono_right hDc) (hdis₁.mono_right hDc)
    refine ⟨_, _, _, ?_, heq3⟩
    rw [Tree.dagger_fix]
    exact hx₁.bind hd' (hdis₁.mono_right hDc) h3
  induction h with
  | @done e w w' B y h hB =>
    rintro x rfl hgood
    have := key hgood h hB (Exits.ret y w')
    rwa [Finset.union_empty] at this
  | @next e w w₁ w' B B' x' y h hB _ ih =>
    rintro x rfl ⟨h₀, hj, hm⟩
    have hm' : h₀ ∈ {h | (x, h) ∈ I} := hm
    obtain ⟨h₁, hj₁, hm₁⟩ := (hc x).exits hQI hm' hj h (hB.mono_right hDg)
    obtain ⟨B₂, y₂, w₂, hex₂, heq₂⟩ := ih x' rfl ⟨h₁, hj₁, hm₁⟩
    have := key ⟨h₀, hj, hm⟩ h hB hex₂
    rwa [← Res.nu_mk, ← heq₂, Res.nu_mk] at this

theorem LoopDiverges.proof_smul (hE : M.Equivariant) (hcs : FunSupports (↑sc : Set 𝔸) c)
    {π : FinPerm 𝔸} (hπ : ∀ a ∈ D, π a = a) (hD : sc ⊆ D) {x : X} {w : W}
    (h : M.LoopDiverges c D x w) : M.LoopDiverges c D (π • x) (π • w) := by
  obtain ⟨𝓓, h0, hstep⟩ := h
  refine ⟨fun x w => 𝓓 (π⁻¹ • x) (π⁻¹ • w), by simpa using h0, fun x w hx => ?_⟩
  have hcx : π • c (π⁻¹ • x) = c x := by
    rw [hcs π (fun a ha => hπ a (hD (Finset.mem_coe.1 ha))), smul_inv_smul]
  rcases hstep _ _ hx with h1 | ⟨B, x', w', hex, hB, h2⟩
  · left
    have := h1.smul hE π
    rwa [hcx, smul_inv_smul] at this
  · right
    have := hex.smul hE π
    rw [hcx, smul_inv_smul, Sum.smul_inr] at this
    refine ⟨B.map π.toEmbedding, π • x', π • w', this, ?_, by simpa using h2⟩
    rw [Finset.disjoint_left]
    intro a ha haD
    rw [FinPerm.mem_map] at ha
    have hinv : π⁻¹ a = a := fixes_inv (s := (↑D : Set 𝔸)) (fun a ha => hπ a ha) a haD
    rw [hinv] at ha
    exact Finset.disjoint_left.1 hB ha haD

theorem LoopDiverges.proof_agree (hE : M.Equivariant)
    (hcs : FunSupports (↑sc : Set 𝔸) c) (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c x) {h | (x, h) ∈ I} (sumPost Q I))
    (hcc : ∀ x, M.Agree (c x) (c' x) {h | (x, h) ∈ I}) (hD : supp g ∪ sQI ∪ sc ⊆ D)
    {x : X} {w : W} (h : M.LoopDiverges c D x w) (hgood : ∃ h, SepAlg.Join h g w ∧ (x, h) ∈ I) :
    M.LoopDiverges c' D x w := by
  have hDg : supp g ∪ sQI ⊆ D := Finset.subset_union_left.trans hD
  have hDc : sc ⊆ D := Finset.subset_union_right.trans hD
  refine ⟨fun x w => (∃ h, SepAlg.Join h g w ∧ (x, h) ∈ I) ∧ M.LoopDiverges c D x w,
    ⟨hgood, h⟩, ?_⟩
  rintro x w ⟨⟨h₀, hj, hm⟩, hl⟩
  have hm' : h₀ ∈ {h | (x, h) ∈ I} := hm
  have hnf := (hc x h₀ hm' g w hj).1
  rcases hl.unfold with h1 | ⟨B, x', w₁, hex, hB, hl'⟩
  · exact Or.inl (((out_eq_iff.1 (hcc x h₀ hm' g w hj)).2 hnf).2.1 h1)
  · obtain ⟨B₁, z₁, w₁', hx₁, heq, hdis₁⟩ := (hcc x).proof_exit hE hm' hj hnf hex D
    obtain ⟨π, hπ, hfix, -, -⟩ := Res.exists_perm_of_mk_eq heq D hB hdis₁
    have e1 : π • (Sum.inr x' : Y ⊕ X) = z₁ := congrArg Prod.fst hπ
    have e2 : π • w₁ = w₁' := congrArg Prod.snd hπ
    subst e1 e2
    have hx₁' : M.Exits (c' x) w B₁ (Sum.inr (π • x')) (π • w₁) := hx₁
    obtain ⟨h₁, hj₁, hm₁⟩ :=
      ((hc x).of_agree (hcc x)).exits hQI hm' hj hx₁' (hdis₁.mono_right hDg)
    exact Or.inr ⟨B₁, π • x', π • w₁, hx₁', hdis₁, ⟨h₁, hj₁, hm₁⟩, hl'.proof_smul hE hcs hfix hDc⟩

theorem Agree.proof_dagger_aux (hE : M.Equivariant) (hI : M.NoInvent)
    (hcs : FunSupports (↑sc : Set 𝔸) c) (hcs' : FunSupports (↑sc' : Set 𝔸) c')
    (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c x) {h | (x, h) ∈ I} (sumPost Q I))
    (hcc : ∀ x, M.Agree (c x) (c' x) {h | (x, h) ∈ I}) {x : X} {h w : W} (hh : (x, h) ∈ I)
    (hj : SepAlg.Join h g w) :
    (∀ o, M.ExitsTo (Tree.dagger c x) w o → M.ExitsTo (Tree.dagger c' x) w o) ∧
      (M.Diverges (Tree.dagger c x) w → M.Diverges (Tree.dagger c' x) w) := by
  constructor
  · rintro o ⟨B, y, w', hex, rfl⟩
    obtain ⟨B₁, y₁, w₁, hr, heq⟩ := hex.rounds hE hcs
      (D := supp g ∪ sQI ∪ sc ∪ sc' ∪ supp x) (by
        intro a; simp only [Finset.mem_union]; tauto)
    rw [heq]
    exact hr.proof_agree hE hI hcs' hQI hc hcc (by
      intro a; simp only [Finset.mem_union]; tauto) x rfl ⟨h, hj, hh⟩
  · intro hdiv
    exact ((hdiv.rounds hE hcs (supp g ∪ sQI ∪ sc ∪ sc')).proof_agree hE hcs hQI hc hcc
      (by intro a; simp only [Finset.mem_union]; tauto) ⟨h, hj, hh⟩).diverges hE hcs'
      (by intro a; simp only [Finset.mem_union]; tauto)

theorem Agree.proof_dagger (hE : M.Equivariant) (hI : M.NoInvent)
    (hcs : FunSupports (↑sc : Set 𝔸) c) (hcs' : FunSupports (↑sc' : Set 𝔸) c')
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c x) {h | (x, h) ∈ I} (sumPost Q I))
    (hcc : ∀ x, M.Agree (c x) (c' x) {h | (x, h) ∈ I}) (x : X) :
    M.Agree (Tree.dagger c x) (Tree.dagger c' x) {h | (x, h) ∈ I} := by
  intro h hh g w hj
  have hc' := fun x => (hc x).of_agree (hcc x)
  have hT := Triple.dagger hE hcs hQ hQI hc x
  have hT' := Triple.dagger hE hcs' hQ hQI hc' x
  obtain ⟨e1, d1⟩ := Agree.proof_dagger_aux hE hI hcs hcs' hQI hc hcc hh hj
  obtain ⟨e2, d2⟩ := Agree.proof_dagger_aux hE hI hcs' hcs hQI hc' (fun x => (hcc x).symm) hh hj
  exact out_eq_iff.2 ⟨⟨fun hf => ((hT h hh g w hj).1 hf).elim,
    fun hf => ((hT' h hh g w hj).1 hf).elim⟩, fun _ => ⟨fun o => ⟨e1 o, e2 o⟩, d1, d2⟩⟩

theorem TripleTotal.proof_dagger (hE : M.Equivariant)
    (hcs : FunSupports (↑sc : Set 𝔸) c) {ι : Type*} {r : ι → ι → Prop} (hwf : WellFounded r)
    {I : ι → Set (X × W)} {sU : Finset 𝔸} {sL : ι → Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hU : Supports (↑sU : Set 𝔸) {p | ∃ n, p ∈ I n})
    (hL : ∀ n, Supports (↑(sL n) : Set 𝔸) {p | ∃ m, r m n ∧ p ∈ I m})
    (hc : ∀ x n, M.TripleTotal (c x) {h | (x, h) ∈ I n}
      (sumPost Q {p | ∃ m, r m n ∧ p ∈ I m})) (x : X) (n : ι) :
    M.TripleTotal (Tree.dagger c x) {h | (x, h) ∈ I n} Q := by
  have hcU : ∀ x, M.Triple (c x) {h | (x, h) ∈ {p | ∃ n, p ∈ I n}}
      (sumPost Q {p | ∃ n, p ∈ I n}) := by
    rintro x h ⟨n, hn⟩
    exact ((hc x n).1.proof_conseq hE (proof_supports_sumPost hQ (hL n)) (proof_supports_sumPost hQ hU)
      subset_rfl (proof_sumPost_mono Q fun p ⟨m, _, hm⟩ => ⟨m, hm⟩)) h hn
  have hT := fun x => Triple.dagger hE hcs hQ (proof_supports_sumPost hQ hU) hcU x
  refine ⟨fun h hh => hT x h ⟨n, hh⟩, ?_⟩
  induction n using hwf.induction generalizing x with
  | _ n ih =>
    intro h hh g w hj
    obtain ⟨hTn, htot⟩ := hc x n
    obtain ⟨hnd, hnb⟩ := htot h hh g w hj
    have hsub : supp g ∪ (sQ ∪ sL n) ⊆ supp g ∪ (sQ ∪ sL n) ∪ sc ∪ supp x := by
      intro a; simp only [Finset.mem_union]; tauto
    have hsub' : sc ⊆ supp g ∪ (sQ ∪ sL n) ∪ sc ∪ supp x := by
      intro a; simp only [Finset.mem_union]; tauto
    have hsub'' : sc ∪ supp x ⊆ supp g ∪ (sQ ∪ sL n) ∪ sc ∪ supp x := by
      intro a; simp only [Finset.mem_union]; tauto
    constructor
    · intro hdiv
      rcases (hdiv.rounds hE hcs (supp g ∪ (sQ ∪ sL n) ∪ sc ∪ supp x)).unfold with
        h1 | ⟨B, x', w₁, hex, hB, hl⟩
      · exact hnd h1
      · obtain ⟨h₁, hj₁, m, hm, hm₁⟩ :=
          hTn.exits (proof_supports_sumPost hQ (hL n)) hh hj hex (hB.mono_right hsub)
        exact (ih m hm x' h₁ hm₁ g w₁ hj₁).1 (hl.diverges hE hcs hsub')
    · intro hbl
      have hr := Halts.rounds hE hE.block hcs ((M.blocked_iff_halts _ _).1 hbl)
        (D := supp g ∪ (sQ ∪ sL n) ∪ sc ∪ supp x) hsub''
      cases hr with
      | here h1 => exact hnb h1
      | @next _ _ w₁ _ x' hex hB hr' =>
        obtain ⟨h₁, hj₁, m, hm, hm₁⟩ :=
          hTn.exits (proof_supports_sumPost hQ (hL n)) hh hj hex (hB.mono_right hsub)
        have := hr'.halts hE hE.block hcs hsub'
        rw [← Tree.dagger_fix] at this
        exact (ih m hm x' h₁ hm₁ g w₁ hj₁).2 this

end Dagger

end Machine

end SSA
