module

public import Silmaril.SSA.KrishnaswamiCAS.RA.SafeNames.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafeNames.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type}
  [NomSepAlg 𝔸 Mem] {MR : Machine 𝔸 (S.withView 𝔸) Mem} {Fml : Type} [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 Mem Fml} {X : Type} [Nominal 𝔸 X]

theorem RPrecise.proof_smul
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (V : RA.View 𝔸) (p : Part 𝔸 Mem Fml), p ∈ semR φ V →
      π • p ∈ semR (π • φ) (π • V))
    (π : FinPerm 𝔸) {P : Fml} (h : RPrecise semR P) : RPrecise semR (π • P) := by
  intro V z p p' hp hp' hs hs'
  have h1 : π⁻¹ • p ∈ semR P (π⁻¹ • V) := by
    have := hsem π⁻¹ _ V p hp
    rwa [inv_smul_smul] at this
  have h2 : π⁻¹ • p' ∈ semR P (π⁻¹ • V) := by
    have := hsem π⁻¹ _ V p' hp'
    rwa [inv_smul_smul] at this
  obtain ⟨r, hr⟩ := hs
  obtain ⟨r', hr'⟩ := hs'
  have h3 := h (π⁻¹ • V) (π⁻¹ • z) _ _ h1 h2 ⟨π⁻¹ • r, NomSepAlg.join_smul π⁻¹ hr⟩
    ⟨π⁻¹ • r', NomSepAlg.join_smul π⁻¹ hr'⟩
  exact MulAction.injective π⁻¹ h3

theorem proof_step_smul_ne_none (hE : MR.Equivariant) (π : FinPerm 𝔸) {k : S.Kind} {v : S.Arg k}
    {V : RA.View 𝔸} {m : Mem} (h : MR.step (⟨k, (v, V)⟩ : (S.withView 𝔸).Act) m ≠ none) :
    MR.step (⟨k, (π • v, π • V)⟩ : (S.withView 𝔸).Act) (π • m) ≠ none :=
  Machine.step_smul_ne_none hE π h

theorem proof_actStep_smul (hE : MR.Equivariant) (π : FinPerm 𝔸) {k : S.Kind} {v : S.Arg k}
    {V V' : RA.View 𝔸} {m m' : Mem} {B : Finset 𝔸} {b : S.Ret k}
    (h : MR.ActStep (⟨k, (v, V)⟩ : (S.withView 𝔸).Act) m B (b, V') m') :
    MR.ActStep (⟨k, (π • v, π • V)⟩ : (S.withView 𝔸).Act) (π • m) (B.map π.toEmbedding)
      (π • b, π • V') (π • m') :=
  Machine.ActStep.smul hE π h

section Smul

variable {Q Q' : RPostQ 𝔸 Mem Fml X} {Sp Sp' : RPostS 𝔸 Mem Fml} {D D' : Finset 𝔸}
  {V V' : RA.View 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 Mem Fml}

theorem RSafeD.proof_cast (hs : RSafeD MR semR Q Sp D V c p) (hD : D = D') (hV : V = V') (hc : c = c')
    (hp : p = p') : RSafeD MR semR Q Sp D' V' c' p' := by
  subst hD hV hc hp
  exact hs

theorem RSafeD.proof_smul (hE : MR.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (V : RA.View 𝔸) (p : Part 𝔸 Mem Fml), p ∈ semR φ V →
      π • p ∈ semR (π • φ) (π • V))
    (π : FinPerm 𝔸)
    (hQ : ∀ D₁ y, y ∈ Q D₁ → π • y ∈ Q' (D₁.map π.toEmbedding))
    (hSp : ∀ D₁ y, y ∈ Sp D₁ → π • y ∈ Sp' (D₁.map π.toEmbedding))
    (hs : RSafeD MR semR Q Sp D V c p) :
    RSafeD MR semR Q' Sp' (D.map π.toEmbedding) (π • V) (π • c) (π • p) := by
  refine RSafeD.coind (R := fun Q' Sp' D' V' c' p' => ∃ (Q : RPostQ 𝔸 Mem Fml X)
      (Sp : RPostS 𝔸 Mem Fml),
      (∀ D₁ y, y ∈ Q D₁ → π • y ∈ Q' (D₁.map π.toEmbedding)) ∧
      (∀ D₁ y, y ∈ Sp D₁ → π • y ∈ Sp' (D₁.map π.toEmbedding)) ∧
      RSafeD MR semR Q Sp (D'.map π⁻¹.toEmbedding) (π⁻¹ • V') (π⁻¹ • c') (π⁻¹ • p')) ?_
    ⟨Q, Sp, hQ, hSp, hs.proof_cast (FinPerm.map_map_inv π D).symm (inv_smul_smul π V).symm
      (inv_smul_smul π c).symm (inv_smul_smul π p).symm⟩
  clear hQ hSp hs
  rintro Q' Sp' D' V' c' p' ⟨Q, Sp, hQ, hSp, hs⟩
  have hF := hs.unfold
  -- a name that is not known is not known before the permutation
  have hmem : ∀ a, a ∉ D' → π⁻¹ a ∉ D'.map π⁻¹.toEmbedding := fun a ha h' => ha (by
    rw [FinPerm.mem_map, inv_inv, FinPerm.apply_inv_self] at h'
    exact h')
  have hins : ∀ a, insert (π⁻¹ a) (D'.map π⁻¹.toEmbedding) = (insert a D').map π⁻¹.toEmbedding :=
    fun a => by
      rw [Finset.map_insert]
      rfl
  have hun : ∀ (x : Part 𝔸 Mem Fml) (U : RA.View 𝔸),
      D'.map π⁻¹.toEmbedding ∪ supp (π⁻¹ • x) ∪ supp (π⁻¹ • U) =
        (D' ∪ supp x ∪ supp U).map π⁻¹.toEmbedding := fun x U => by
    rw [Finset.map_union, Finset.map_union, map_supp, map_supp]
  have hsemi : ∀ (φ : Fml) (U : RA.View 𝔸) (q : Part 𝔸 Mem Fml), q ∈ semR (π • φ) U →
      π⁻¹ • q ∈ semR φ (π⁻¹ • U) := fun φ U q hq => by
    have := hsem π⁻¹ _ U q hq
    rwa [inv_smul_smul] at this
  have hsemf : ∀ (φ : Fml) (q : Part 𝔸 Mem Fml), q ∈ semR φ (π⁻¹ • V') →
      π • q ∈ semR (π • φ) V' := fun φ q hq => by
    have := hsem π _ _ q hq
    rwa [smul_inv_smul] at this
  have hjb : ∀ {a b z : Part 𝔸 Mem Fml}, Join (π • a) b z → Join a (π⁻¹ • b) (π⁻¹ • z) :=
    fun {a b z} h => by
      have := NomSepAlg.join_smul π⁻¹ h
      rwa [inv_smul_smul] at this
  have hjf : ∀ {a b : Part 𝔸 Mem Fml}, Join a b (π⁻¹ • p') → Join (π • a) (π • b) p' :=
    fun {a b} h => by
      have := NomSepAlg.join_smul π h
      rwa [smul_inv_smul] at this
  exact
    { sup := by
        have := supports_map_smul π hF.sup
        rwa [FinPerm.map_inv_map, smul_inv_smul] at this
      view := by
        have := hF.view
        rw [← map_supp] at this
        exact Finset.map_subset_map.1 this
      ret := fun x e => by
        have e' : π⁻¹ • c' = Tree.ret (π⁻¹ • x) := by rw [e, Tree.smul_ret]
        have := hQ _ _ (hF.ret _ e')
        rw [FinPerm.map_inv_map] at this
        have e2 : π • ((π⁻¹ • x, π⁻¹ • V', π⁻¹ • p') : X × RA.View 𝔸 × Part 𝔸 Mem Fml) =
            (x, V', p') := by
          show (π • π⁻¹ • x, π • π⁻¹ • V', π • π⁻¹ • p') = _
          rw [smul_inv_smul, smul_inv_smul, smul_inv_smul]
        rwa [e2] at this
      stop := fun κ e => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSigF 𝔸 Fml S).Act)
            fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.smul_inv_node_mk π _ _ κ
        have := hSp _ _ (hF.stop _ e')
        rw [FinPerm.map_inv_map] at this
        have e2 : π • ((π⁻¹ • V', π⁻¹ • p') : RA.View 𝔸 × Part 𝔸 Mem Fml) = (V', p') := by
          show (π • π⁻¹ • V', π • π⁻¹ • p') = _
          rw [smul_inv_smul, smul_inv_smul]
        rwa [e2] at this
      base := fun k v κ e g m hj => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inl k, π⁻¹ • v⟩ : (thrSigF 𝔸 Fml S).Act)
            fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.smul_inv_node_mk π _ _ κ
        have hj' : Join (π⁻¹ • p').1 (π⁻¹ • g) (π⁻¹ • m) := NomSepAlg.join_smul π⁻¹ hj
        obtain ⟨hnf, hst⟩ := hF.base k (π⁻¹ • v) _ e' _ _ hj'
        refine ⟨?_, fun B b V'' m' hstep hd => ?_⟩
        · have := proof_step_smul_ne_none hE π hnf
          rwa [smul_inv_smul, smul_inv_smul, smul_inv_smul] at this
        · obtain ⟨h₀, hj₀, hr⟩ := hst (B.map π⁻¹.toEmbedding) (π⁻¹ • b) (π⁻¹ • V'') (π⁻¹ • m')
            (proof_actStep_smul hE π⁻¹ hstep) ((Finset.disjoint_map _).2 hd)
          refine ⟨π • h₀, ?_, Q, Sp, hQ, hSp, hr.proof_cast ?_ rfl ?_ ?_⟩
          · have := NomSepAlg.join_smul π hj₀
            rwa [smul_inv_smul, smul_inv_smul] at this
          · rw [Finset.map_union, Finset.map_union, map_supp, map_supp]
            rfl
          · show π⁻¹ • κ (π • π⁻¹ • b) = _
            rw [smul_inv_smul]
          · show _ = (π⁻¹ • π • h₀, π⁻¹ • p'.2)
            rw [inv_smul_smul]
            rfl
      fork := fun P Qf κ e => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inr .fork, (π⁻¹ • P, π⁻¹ • Qf)⟩ :
            (thrSigF 𝔸 Fml S).Act) fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.smul_inv_node_mk π _ _ κ
        obtain ⟨hP, pc, pp, hpc, hj, h⟩ := hF.fork _ _ _ e'
        refine ⟨?_, π • pc, π • pp, ?_, hjf hj, fun a ha => ⟨?_, fun pp'' hpp => ?_⟩⟩
        · have := hP.proof_smul hsem π
          rwa [smul_inv_smul] at this
        · have := hsemf _ _ hpc
          rwa [smul_inv_smul] at this
        · refine ⟨fun _ => ∅, stopPost semR (π⁻¹ • Qf), fun _ _ h' => False.elim h',
            fun _ y hy => ?_,
            ((h _ (hmem a ha)).1).proof_cast (hins a) rfl rfl (inv_smul_smul π pc).symm⟩
          have := hsem π _ y.1 y.2 hy
          rwa [smul_inv_smul] at this
        · have hpp' : Join pp (hdl Mem (π⁻¹ a) (π⁻¹ • Qf)) (π⁻¹ • pp'') := by
            have := hjb hpp
            rwa [smul_hdl] at this
          refine ⟨Q, Sp, hQ, hSp, ((h _ (hmem a ha)).2 _ hpp').proof_cast (hins a) rfl ?_ rfl⟩
          show π⁻¹ • κ (Sum.inl (π (π⁻¹ a))) = π⁻¹ • κ (Sum.inl a)
          rw [FinPerm.apply_inv_self]
      join := fun a κ e => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inr .join, π⁻¹ a⟩ : (thrSigF 𝔸 Fml S).Act)
            fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.smul_inv_node_mk π _ _ κ
        obtain ⟨Qf, p₀, hj, h⟩ := hF.join _ _ e'
        refine ⟨π • Qf, π • p₀, ?_, fun Va pq hpq p'' hp'' => ?_⟩
        · have := hjf hj
          rwa [smul_hdl, FinPerm.apply_inv_self] at this
        · exact ⟨Q, Sp, hQ, hSp,
            (h _ _ (hsemi _ _ _ hpq) _ (hjb hp'')).proof_cast (hun pq Va) rfl rfl rfl⟩
      detach := fun a κ e => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inr .detach, π⁻¹ a⟩ : (thrSigF 𝔸 Fml S).Act)
            fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.smul_inv_node_mk π _ _ κ
        obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach _ _ e'
        refine ⟨π • Qf, π • p₀, ?_, fun Va pq hpq => ?_,
          Q, Sp, hQ, hSp, h.proof_cast rfl rfl rfl (inv_smul_smul π p₀).symm⟩
        · have := hjf hj
          rwa [smul_hdl, FinPerm.apply_inv_self] at this
        · have := he _ _ (hsemi _ _ _ hpq)
          rw [inv_smul_eq_iff] at this
          rw [this]
          exact NomSepAlg.smul_emp π
      newlock := fun Rf κ e => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inr .newlock, π⁻¹ • Rf⟩ : (thrSigF 𝔸 Fml S).Act)
            fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.smul_inv_node_mk π _ _ κ
        obtain ⟨hP, pR, p₀, hm, hj, h⟩ := hF.newlock _ _ e'
        refine ⟨?_, π • pR, π • p₀, ?_, hjf hj, fun ℓ hl p'' hp'' => ?_⟩
        · have := hP.proof_smul hsem π
          rwa [smul_inv_smul] at this
        · have := hsemf _ _ hm
          rwa [smul_inv_smul] at this
        · have hp₁ : Join p₀ (cell Mem (π⁻¹ ℓ) (LCell.full false (π⁻¹ • Rf))) (π⁻¹ • p'') := by
            have := hjb hp''
            rwa [smul_cell] at this
          refine ⟨Q, Sp, hQ, hSp, (h _ (hmem ℓ hl) _ hp₁).proof_cast (hins ℓ) rfl ?_ rfl⟩
          show π⁻¹ • κ (π (π⁻¹ ℓ)) = π⁻¹ • κ ℓ
          rw [FinPerm.apply_inv_self]
      acquire := fun ℓ κ e => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inr .acquire, π⁻¹ ℓ⟩ : (thrSigF 𝔸 Fml S).Act)
            fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.smul_inv_node_mk π _ _ κ
        obtain ⟨cl, p₀, hh, hj, h⟩ := hF.acquire _ _ e'
        refine ⟨π • cl, π • p₀, hh, ?_, fun Vl pR hpR p₁ p'' h1 h2 => ?_⟩
        · have := hjf hj
          rwa [smul_cell, FinPerm.apply_inv_self] at this
        · have h1' : Join p₀ (cell Mem (π⁻¹ ℓ) (cl.setHeld true)) (π⁻¹ • p₁) := by
            have := hjb h1
            rw [smul_cell] at this
            have e3 : π⁻¹ • (π • cl).setHeld true = cl.setHeld true :=
              LCell.ext rfl rfl (inv_smul_smul π cl.fml)
            rwa [e3] at this
          have h2' : Join (π⁻¹ • p₁) (π⁻¹ • pR) (π⁻¹ • p'') := NomSepAlg.join_smul π⁻¹ h2
          exact ⟨Q, Sp, hQ, hSp,
            (h _ _ (hsemi _ _ _ hpR) _ _ h1' h2').proof_cast (hun pR Vl) rfl rfl rfl⟩
      release := fun ℓ κ e => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inr .release, π⁻¹ ℓ⟩ : (thrSigF 𝔸 Fml S).Act)
            fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.smul_inv_node_mk π _ _ κ
        obtain ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', h⟩ := hF.release _ _ e'
        refine ⟨π • cl, π • p₀, π • pR, π • p₁, hh, hpr.proof_smul hsem π, ?_, hsemf _ _ hm,
          NomSepAlg.join_smul π hj', fun p'' hp'' => ?_⟩
        · have := hjf hj
          rwa [smul_cell, FinPerm.apply_inv_self] at this
        · have hp₁ : Join p₁ (cell Mem (π⁻¹ ℓ) (cl.setHeld false)) (π⁻¹ • p'') := by
            have := hjb hp''
            rw [smul_cell] at this
            have e3 : π⁻¹ • (π • cl).setHeld false = cl.setHeld false :=
              LCell.ext rfl rfl (inv_smul_smul π cl.fml)
            rwa [e3] at this
          exact ⟨Q, Sp, hQ, hSp, (h _ hp₁).proof_cast rfl rfl rfl rfl⟩
      destroy := fun ℓ κ e => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inr .destroy, π⁻¹ ℓ⟩ : (thrSigF 𝔸 Fml S).Act)
            fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.smul_inv_node_mk π _ _ κ
        obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy _ _ e'
        refine ⟨π • Rf, π • p₀, ?_, fun Vl pR hpR p'' hp'' => ?_⟩
        · have := hjf hj
          rwa [smul_cell, FinPerm.apply_inv_self] at this
        · exact ⟨Q, Sp, hQ, hSp,
            (h _ _ (hsemi _ _ _ hpR) _ (hjb hp'')).proof_cast (hun pR Vl) rfl rfl rfl⟩ }

end Smul

section Names

variable {Q : RPostQ 𝔸 Mem Fml X} {Sp : RPostS 𝔸 Mem Fml} {D : Finset 𝔸} {V : RA.View 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}

theorem RSafeD.proof_names (hW1 : NomSepAlg.W1 𝔸 Mem) (hs : RSafeD MR semR Q Sp D V c p)
    (hp : supp p ⊆ D) :
    RSafeD MR semR (fun D => {y | y ∈ Q D ∧ supp y.2.2 ⊆ D})
      (fun D => {y | y ∈ Sp D ∧ supp y.2 ⊆ D}) D V c p := by
  refine RSafeD.coind (R := fun Q' Sp' D V c p => RSafeD MR semR Q' Sp' D V c p ∨
    ∃ (Q : RPostQ 𝔸 Mem Fml X) (Sp : RPostS 𝔸 Mem Fml),
      Q' = (fun D => {y | y ∈ Q D ∧ supp y.2.2 ⊆ D}) ∧
      Sp' = (fun D => {y | y ∈ Sp D ∧ supp y.2 ⊆ D}) ∧ supp p ⊆ D ∧
      RSafeD MR semR Q Sp D V c p) ?_ (Or.inr ⟨Q, Sp, rfl, rfl, hp, hs⟩)
  clear hs hp
  rintro Q' Sp' D V c p (hs | ⟨Q, Sp, rfl, rfl, hp, hs⟩)
  · exact hs.unfold.mono fun _ _ _ _ _ _ h => Or.inl h
  have hF := hs.unfold
  have hc := hF.sup
  have hW : NomSepAlg.W1 𝔸 (Part 𝔸 Mem Fml) := part_W1 hW1
  have hl : ∀ {a b z : Part 𝔸 Mem Fml}, Join a b z → supp a ⊆ supp z := fun {a b z} h => by
    rw [hW _ _ _ h]
    exact Finset.subset_union_left
  have hr : ∀ {a b z : Part 𝔸 Mem Fml}, Join a b z → supp b ⊆ supp z := fun {a b z} h => by
    rw [hW _ _ _ h]
    exact Finset.subset_union_right
  have hz : ∀ {a b z : Part 𝔸 Mem Fml} {E : Finset 𝔸}, Join a b z → supp a ⊆ E → supp b ⊆ E →
      supp z ⊆ E := fun {a b z E} h ha hb => by
    rw [hW _ _ _ h]
    exact Finset.union_subset ha hb
  have mk : ∀ (D' : Finset 𝔸) (V' : RA.View 𝔸) (c' : Tree (thrSigF 𝔸 Fml S).R X)
      (p' : Part 𝔸 Mem Fml), supp p' ⊆ D' → RSafeD MR semR Q Sp D' V' c' p' →
      (RSafeD MR semR (fun D => {y | y ∈ Q D ∧ supp y.2.2 ⊆ D})
          (fun D => {y | y ∈ Sp D ∧ supp y.2 ⊆ D}) D' V' c' p' ∨
        ∃ (Q₁ : RPostQ 𝔸 Mem Fml X) (Sp₁ : RPostS 𝔸 Mem Fml),
          (fun D => {y | y ∈ Q D ∧ supp y.2.2 ⊆ D}) =
            (fun D => {y | y ∈ Q₁ D ∧ supp y.2.2 ⊆ D}) ∧
          (fun D => {y | y ∈ Sp D ∧ supp y.2 ⊆ D}) =
            (fun D => {y | y ∈ Sp₁ D ∧ supp y.2 ⊆ D}) ∧ supp p' ⊆ D' ∧
          RSafeD MR semR Q₁ Sp₁ D' V' c' p') :=
    fun _ _ _ _ hp' h => Or.inr ⟨Q, Sp, rfl, rfl, hp', h⟩
  exact
    { sup := hc
      view := hF.view
      ret := fun x e => ⟨hF.ret x e, hp⟩
      stop := fun κ e => ⟨hF.stop κ e, hp⟩
      base := fun k v κ e g m hj => by
        obtain ⟨hnf, hst⟩ := hF.base k v κ e g m hj
        refine ⟨hnf, fun B b V' m' hstep hd => ?_⟩
        obtain ⟨p', hj', hr'⟩ := hst B b V' m' hstep hd
        refine ⟨p', hj', mk _ _ _ _ ?_ hr'⟩
        rw [supp_prod]
        refine Finset.union_subset (fun a ha => Finset.mem_union_right _ ?_) fun a ha =>
          Finset.mem_union_left _ (Finset.mem_union_left _ (hp (by
            rw [show p = (p.1, p.2) from rfl, supp_prod]
            exact Finset.mem_union_right _ ha)))
        rw [supp_prod, hW1 _ _ _ hj']
        exact Finset.mem_union_right _ (Finset.mem_union_left _ ha)
      fork := fun P Qf κ e => by
        subst e
        obtain ⟨hP, pc, pp, hpc, hj, h⟩ := hF.fork P Qf κ rfl
        have harg : supp (𝔸 := 𝔸) ((P, Qf) : Fml × Fml) ⊆ D :=
          supp_subset (Machine.supports_arg (Tree.supports_node_act hc))
        have hQf : supp Qf ⊆ D := fun a ha => harg (by
          rw [supp_prod]
          exact Finset.mem_union_right _ ha)
        exact ⟨hP, pc, pp, hpc, hj, fun a ha => ⟨Or.inl (h a ha).1, fun pp' hpp' =>
          mk _ _ _ _ (hz hpp' ((hr hj).trans (hp.trans (Finset.subset_insert a D))) (by
            rw [supp_hdl]
            exact Finset.insert_subset_insert a hQf)) ((h a ha).2 pp' hpp')⟩⟩
      join := fun a κ e => by
        obtain ⟨Qf, p₀, hj, h⟩ := hF.join a κ e
        exact ⟨Qf, p₀, hj, fun Va pq hpq p' hp' =>
          mk _ _ _ _ (hz hp' ((hl hj).trans (hp.trans
              (Finset.subset_union_left.trans Finset.subset_union_left)))
            (Finset.subset_union_right.trans Finset.subset_union_left)) (h Va pq hpq p' hp')⟩
      detach := fun a κ e => by
        obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach a κ e
        exact ⟨Qf, p₀, hj, he, mk _ _ _ _ ((hl hj).trans hp) h⟩
      newlock := fun Rf κ e => by
        subst e
        obtain ⟨hP, pR, p₀, hm, hj, h⟩ := hF.newlock Rf κ rfl
        have hRf : supp (𝔸 := 𝔸) (Rf : Fml) ⊆ D :=
          supp_subset (Machine.supports_arg (Tree.supports_node_act hc))
        exact ⟨hP, pR, p₀, hm, hj, fun ℓ hℓ p' hp' =>
          mk _ _ _ _ (hz hp' ((hr hj).trans (hp.trans (Finset.subset_insert ℓ D))) (by
            rw [supp_cell]
            exact Finset.insert_subset_insert ℓ hRf)) (h ℓ hℓ p' hp')⟩
      acquire := fun ℓ κ e => by
        obtain ⟨cl, p₀, hh, hj, h⟩ := hF.acquire ℓ κ e
        have hcl : supp (cell Mem ℓ cl) ⊆ D := (hr hj).trans hp
        refine ⟨cl, p₀, hh, hj, fun Vl pR hpR p₁ p' h1 h2 =>
          mk _ _ _ _ (hz h2 (hz h1 ((hl hj).trans (hp.trans
              (Finset.subset_union_left.trans Finset.subset_union_left))) ?_)
            (Finset.subset_union_right.trans Finset.subset_union_left)) (h Vl pR hpR p₁ p' h1 h2)⟩
        rw [supp_cell] at hcl ⊢
        exact hcl.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      release := fun ℓ κ e => by
        obtain ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', h⟩ := hF.release ℓ κ e
        have hcl : supp (cell Mem ℓ cl) ⊆ D := (hr hj).trans hp
        refine ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', fun p' hp' =>
          mk _ _ _ _ (hz hp' ((hr hj').trans ((hl hj).trans hp)) ?_) (h p' hp')⟩
        rw [supp_cell] at hcl ⊢
        exact hcl
      destroy := fun ℓ κ e => by
        obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy ℓ κ e
        exact ⟨Rf, p₀, hj, fun Vl pR hpR p' hp' =>
          mk _ _ _ _ (hz hp' ((hl hj).trans (hp.trans
              (Finset.subset_union_left.trans Finset.subset_union_left)))
            (Finset.subset_union_right.trans Finset.subset_union_left)) (h Vl pR hpR p' hp')⟩ }

end Names

theorem RSafeD.proof_forget_names (hE : MR.Equivariant) (hW1 : NomSepAlg.W1 𝔸 Mem)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (V : RA.View 𝔸) (p : Part 𝔸 Mem Fml), p ∈ semR φ V →
      π • p ∈ semR (π • φ) (π • V))
    {Q₀ : Set (X × RA.View 𝔸 × Part 𝔸 Mem Fml)} {S₀ : Set (RA.View 𝔸 × Part 𝔸 Mem Fml)}
    {D s : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}
    (hQ : Supports (↑D : Set 𝔸) Q₀) (hS : Supports (↑D : Set 𝔸) S₀)
    (hc : Supports (↑D : Set 𝔸) c) (hV : supp (𝔸 := 𝔸) V ⊆ D) (hp : supp p ⊆ D)
    (hs : RSafeD MR semR (fun _ => Q₀) (fun _ => S₀) (D ∪ s) V c p) :
    RSafeD MR semR (namesPostR Q₀) (namesStopR S₀) D V c p := by
  refine RSafeD.coind (R := fun Q' Sp' D V c p =>
      ∃ (Q₀ : Set (X × RA.View 𝔸 × Part 𝔸 Mem Fml)) (S₀ : Set (RA.View 𝔸 × Part 𝔸 Mem Fml))
        (s : Finset 𝔸), (∀ D', namesPostR Q₀ D' ⊆ Q' D') ∧ (∀ D', namesStopR S₀ D' ⊆ Sp' D') ∧
        Supports (↑D : Set 𝔸) Q₀ ∧ Supports (↑D : Set 𝔸) S₀ ∧ Supports (↑D : Set 𝔸) c ∧
        supp (𝔸 := 𝔸) V ⊆ D ∧ supp p ⊆ D ∧
        RSafeD MR semR (fun _ => Q₀) (fun _ => S₀) (D ∪ s) V c p) ?_
    ⟨Q₀, S₀, s, fun _ => subset_rfl, fun _ => subset_rfl, hQ, hS, hc, hV, hp, hs⟩
  clear hQ hS hc hV hp hs
  rintro Q' Sp' D V c p ⟨Q₀, S₀, s, hQ', hS', hQ, hS, hc, hV, hp, hs⟩
  have hF := hs.unfold
  have hW : NomSepAlg.W1 𝔸 (Part 𝔸 Mem Fml) := part_W1 hW1
  -- the names of the parts of a join
  have hl : ∀ {a b z : Part 𝔸 Mem Fml}, Join a b z → supp a ⊆ supp z := fun {a b z} h => by
    rw [hW _ _ _ h]
    exact Finset.subset_union_left
  have hr : ∀ {a b z : Part 𝔸 Mem Fml}, Join a b z → supp b ⊆ supp z := fun {a b z} h => by
    rw [hW _ _ _ h]
    exact Finset.subset_union_right
  have hz : ∀ {a b z : Part 𝔸 Mem Fml} {E : Finset 𝔸}, Join a b z → supp a ⊆ E → supp b ⊆ E →
      supp z ⊆ E := fun {a b z E} h ha hb => by
    rw [hW _ _ _ h]
    exact Finset.union_subset ha hb
  -- the names known after a step that takes a part at a view
  have hset : ∀ (x : Part 𝔸 Mem Fml) (U : RA.View 𝔸),
      D ∪ s ∪ supp x ∪ supp U = D ∪ supp x ∪ supp U ∪ s := fun x U => by
    ext a
    simp only [Finset.mem_union]
    tauto
  have hsub2 : ∀ (x : Part 𝔸 Mem Fml) (U : RA.View 𝔸), D ⊆ D ∪ supp x ∪ supp U := fun _ _ =>
    Finset.subset_union_left.trans Finset.subset_union_left
  have hsup : ∀ (x : Part 𝔸 Mem Fml) (U : RA.View 𝔸),
      supp (𝔸 := 𝔸) (V ⊔ U) ⊆ D ∪ supp x ∪ supp U := fun x U =>
    (RA.View.supp_sup_subset V U).trans
      (Finset.union_subset (hV.trans (hsub2 x U)) Finset.subset_union_right)
  -- a name that is not known is exchanged for one that is not forgotten either
  have hswap : ∀ a : 𝔸, a ∉ D → ∃ (b : 𝔸) (π : FinPerm 𝔸), b ∉ D ∪ s ∧ (∀ x ∈ D, π x = x) ∧
      π a = b ∧ π b = a ∧ π⁻¹ = π ∧
      (insert b (D ∪ s)).map π.toEmbedding = insert a D ∪ s.map π.toEmbedding := fun a ha => by
    obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (D ∪ s)
    have hbD : b ∉ D := fun h' => hb (Finset.mem_union_left _ h')
    have hπD : ∀ x ∈ D, FinPerm.swap a b x = x := fun x hx =>
      FinPerm.swap_apply_of_ne_of_ne (fun h' => ha (h' ▸ hx)) (fun h' => hbD (h' ▸ hx))
    refine ⟨b, FinPerm.swap a b, hb, hπD, FinPerm.swap_apply_left a b,
      FinPerm.swap_apply_right a b, FinPerm.swap_inv a b, ?_⟩
    rw [Finset.map_insert, Finset.map_union, FinPerm.map_eq_of_fixes hπD, Finset.insert_union]
    exact congrArg (fun z => insert z (D ∪ s.map (FinPerm.swap a b).toEmbedding))
      (FinPerm.swap_apply_right a b)
  exact
    { sup := hc
      view := hV
      ret := fun x e => hQ' D ⟨hF.ret x e, hp⟩
      stop := fun κ e => hS' D ⟨hF.stop κ e, hp⟩
      base := fun k v κ e g m hj => by
        subst e
        obtain ⟨hnf, hst⟩ := hF.base k v κ rfl g m hj
        refine ⟨hnf, fun B b V' m' hstep hd => ?_⟩
        have hBw : Disjoint B (supp m) := by
          obtain ⟨O, -, -, -, hd'⟩ := hstep
          exact hd'
        obtain ⟨π, hπ, hπs⟩ := exists_fresh_perm B (D ∪ supp m) s
          (Finset.disjoint_union_right.2 ⟨hd, hBw⟩)
        have hπD : ∀ a ∈ D, π a = a := fun a ha => hπ a (Finset.mem_union_left _ ha)
        have hπw : ∀ a ∈ supp m, π a = a := fun a ha => hπ a (Finset.mem_union_right _ ha)
        have hiD : ∀ a ∈ D, π⁻¹ a = a := fun a ha => FinPerm.inv_apply_of_fixes (hπD a ha)
        have hiw : ∀ a ∈ supp m, π⁻¹ a = a := fun a ha => FinPerm.inv_apply_of_fixes (hπw a ha)
        have hiD' : ∀ a ∈ (↑D : Set 𝔸), π⁻¹ a = a := fun a ha => hiD a (Finset.mem_coe.1 ha)
        have hv : (π • v : S.Arg k) = v :=
          Machine.supports_arg (Tree.supports_node_act hc) π fun a ha => hπD a (Finset.mem_coe.1 ha)
        have hVπ : π • V = V := smul_eq_of_fixes_supp fun a ha => hπD a (hV ha)
        have hw : π • m = m := smul_eq_of_fixes_supp hπw
        have hstep' : MR.ActStep (⟨k, (v, V)⟩ : (S.withView 𝔸).Act) m (B.map π.toEmbedding)
            (π • b, π • V') (π • m') := by
          have := proof_actStep_smul hE π hstep
          rwa [hv, hVπ, hw] at this
        have hd' : Disjoint (B.map π.toEmbedding) (D ∪ s) := by
          refine Finset.disjoint_union_right.2 ⟨?_, hπs⟩
          rw [← FinPerm.map_eq_of_fixes hπD]
          exact (Finset.disjoint_map _).2 hd
        obtain ⟨h'', hj'', hr''⟩ := hst _ _ _ _ hstep' hd'
        have hg : π⁻¹ • g = g := smul_eq_of_fixes_supp fun a ha => hiw a (by
          rw [hW1 _ _ _ hj]
          exact Finset.mem_union_right _ ha)
        have hjn : Join (π⁻¹ • h'') g m' := by
          have := NomSepAlg.join_smul π⁻¹ hj''
          rwa [hg, inv_smul_smul] at this
        have hpi : π⁻¹ • p = p := smul_eq_of_fixes_supp fun a ha => hiD a (hp ha)
        have e1 : π⁻¹ • (((π • b, π • V'), π • m') : (S.Ret k × RA.View 𝔸) × Mem) =
            ((b, V'), m') := by
          show ((π⁻¹ • π • b, π⁻¹ • π • V'), π⁻¹ • π • m') = _
          rw [inv_smul_smul, inv_smul_smul, inv_smul_smul]
        have hset' : (D ∪ s ∪ supp m ∪
            supp (((π • b, π • V'), π • m') : (S.Ret k × RA.View 𝔸) × Mem)).map π⁻¹.toEmbedding
            = D ∪ supp m ∪ supp (((b, V'), m') : (S.Ret k × RA.View 𝔸) × Mem) ∪
              s.map π⁻¹.toEmbedding := by
          rw [Finset.map_union, Finset.map_union, Finset.map_union, FinPerm.map_eq_of_fixes hiD,
            FinPerm.map_eq_of_fixes hiw, map_supp, e1]
          ext x
          simp only [Finset.mem_union]
          tauto
        have hsub : D ⊆ D ∪ supp m ∪ supp (((b, V'), m') : (S.Ret k × RA.View 𝔸) × Mem) :=
          fun a ha => Finset.mem_union_left _ (Finset.mem_union_left _ ha)
        have hbV : supp (𝔸 := 𝔸) ((b, V') : S.Ret k × RA.View 𝔸) ⊆
            D ∪ supp m ∪ supp (((b, V'), m') : (S.Ret k × RA.View 𝔸) × Mem) := fun a ha =>
          Finset.mem_union_right _ (by
            rw [supp_prod]
            exact Finset.mem_union_left _ ha)
        have hb : Supports (↑(D ∪ supp m ∪
            supp (((b, V'), m') : (S.Ret k × RA.View 𝔸) × Mem)) : Set 𝔸) b :=
          supports_mono (fun a ha => hbV (by
            rw [supp_prod]
            exact Finset.mem_union_left _ ha)) (supp_supports b)
        have hV' : supp (𝔸 := 𝔸) V' ⊆
            D ∪ supp m ∪ supp (((b, V'), m') : (S.Ret k × RA.View 𝔸) × Mem) := fun a ha =>
          hbV (by
            rw [supp_prod]
            exact Finset.mem_union_right _ ha)
        have hpart : π⁻¹ • ((h'', p.2) : Part 𝔸 Mem Fml) = (π⁻¹ • h'', p.2) :=
          Prod.ext rfl (show π⁻¹ • p.2 = p.2 from congrArg Prod.snd hpi)
        have hsm := hr''.proof_smul hE hsem π⁻¹ (Q' := fun _ => Q₀) (Sp' := fun _ => S₀)
          (fun _ _ hy => hQ.smul_mem hiD' hy) (fun _ _ hy => hS.smul_mem hiD' hy)
        refine ⟨π⁻¹ • h'', hjn, Q₀, S₀, s.map π⁻¹.toEmbedding, hQ', hS', supports_mono hsub hQ,
          supports_mono hsub hS, Tree.supports_sub_of_supports hc hsub hb, hV', ?_,
          hsm.proof_cast hset' (inv_smul_smul π V') ((Tree.smul_sub_of_supports hc hiD' _).trans
            (congrArg κ (inv_smul_smul π b))) hpart⟩
        rw [supp_prod]
        refine Finset.union_subset (fun a ha => Finset.mem_union_right _ ?_) fun a ha =>
          hsub (hp (by
            rw [show p = (p.1, p.2) from rfl, supp_prod]
            exact Finset.mem_union_right _ ha))
        rw [supp_prod, hW1 _ _ _ hjn]
        exact Finset.mem_union_right _ (Finset.mem_union_left _ ha)
      fork := fun P Qf κ e => by
        subst e
        obtain ⟨hP, pc, pp, hpc, hj, h⟩ := hF.fork P Qf κ rfl
        have harg : supp (𝔸 := 𝔸) ((P, Qf) : Fml × Fml) ⊆ D :=
          supp_subset (Machine.supports_arg (Tree.supports_node_act hc))
        have hQf : supp Qf ⊆ D := fun a ha => harg (by
          rw [supp_prod]
          exact Finset.mem_union_right _ ha)
        refine ⟨hP, pc, pp, hpc, hj, fun a ha => ?_⟩
        obtain ⟨b, π, hb, hπD, hπa, hπb, hinv, hins⟩ := hswap a ha
        have hπc : ∀ y ∈ (↑D : Set 𝔸), π y = y := fun y hy => hπD y (Finset.mem_coe.1 hy)
        have hQfπ : π • Qf = Qf := smul_eq_of_fixes_supp fun y hy => hπD y (hQf hy)
        have hVπ : π • V = V := smul_eq_of_fixes_supp fun y hy => hπD y (hV hy)
        have hsub : D ⊆ insert a D := Finset.subset_insert a D
        obtain ⟨h1, h2⟩ := h b hb
        refine ⟨⟨∅, {y | y.2 ∈ semR Qf y.1}, s.map π.toEmbedding, fun _ _ hy => hy.1.elim,
          fun _ _ hy => hy.1, supports_set fun _ _ _ h' => h'.elim, ?_,
          Tree.supports_sub_of_supports hc hsub (fun _ _ => rfl), hV.trans hsub,
          (hl hj).trans (hp.trans hsub), ?_⟩,
          fun pp' hpp' => ⟨Q₀, S₀, s.map π.toEmbedding, hQ', hS', supports_mono hsub hQ,
          supports_mono hsub hS, Tree.supports_sub_of_supports hc hsub (fun σ hσ =>
            congrArg Sum.inl (hσ a (Finset.mem_coe.2 (Finset.mem_insert_self a D)))),
          hV.trans hsub,
          hz hpp' ((hr hj).trans (hp.trans hsub)) (by
            rw [supp_hdl]
            exact Finset.insert_subset_insert a hQf), ?_⟩⟩
        · refine supports_set fun σ hσ y hy => ?_
          have := hsem σ Qf y.1 y.2 hy
          rwa [smul_eq_of_fixes_supp fun z hz =>
            hσ z (Finset.mem_coe.2 (Finset.mem_insert_of_mem (hQf hz)))] at this
        · exact (h1.proof_smul hE hsem π (Q := fun _ => ∅) (Q' := fun _ => ∅)
            (Sp' := fun _ => {y | y.2 ∈ semR Qf y.1})
            (fun _ _ h' => h'.elim) (fun _ y hy => by
              have := hsem π Qf y.1 y.2 hy
              rwa [hQfπ] at this)).proof_cast hins hVπ (Tree.smul_sub_of_supports hc hπc _)
            (smul_eq_of_fixes_supp fun y hy => hπD y (hp (hl hj hy)))
        · have hjb : Join pp (hdl Mem b Qf) (π • pp') := by
            have := NomSepAlg.join_smul π hpp'
            rwa [smul_eq_of_fixes_supp fun y hy => hπD y (hp (hr hj hy)), smul_hdl, hπa, hQfπ]
              at this
          have hpp2 : π • π • pp' = pp' := by
            have h3 := smul_inv_smul π pp'
            rwa [hinv] at h3
          exact ((h2 _ hjb).proof_smul hE hsem π (Q' := fun _ => Q₀) (Sp' := fun _ => S₀)
            (fun _ _ hy => hQ.smul_mem hπc hy) (fun _ _ hy => hS.smul_mem hπc hy)).proof_cast hins hVπ
            ((Tree.smul_sub_of_supports hc hπc _).trans (congrArg κ (congrArg Sum.inl hπb))) hpp2
      join := fun a κ e => by
        subst e
        obtain ⟨Qf, p₀, hj, h⟩ := hF.join a κ rfl
        exact ⟨Qf, p₀, hj, fun Va pq hpq p' hp' => ⟨Q₀, S₀, s, hQ', hS',
          supports_mono (hsub2 pq Va) hQ, supports_mono (hsub2 pq Va) hS,
          Tree.supports_sub_of_supports hc (hsub2 pq Va) (fun _ _ => rfl), hsup pq Va,
          hz hp' ((hl hj).trans (hp.trans (hsub2 pq Va)))
            (Finset.subset_union_right.trans Finset.subset_union_left),
          (h Va pq hpq p' hp').proof_cast (hset pq Va) rfl rfl rfl⟩⟩
      detach := fun a κ e => by
        subst e
        obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach a κ rfl
        exact ⟨Qf, p₀, hj, he, Q₀, S₀, s, hQ', hS', hQ, hS,
          Tree.supports_sub_of_supports hc subset_rfl (fun _ _ => rfl), hV, (hl hj).trans hp, h⟩
      newlock := fun Rf κ e => by
        subst e
        obtain ⟨hP, pR, p₀, hm, hj, h⟩ := hF.newlock Rf κ rfl
        have hRf : supp (𝔸 := 𝔸) (Rf : Fml) ⊆ D :=
          supp_subset (Machine.supports_arg (Tree.supports_node_act hc))
        refine ⟨hP, pR, p₀, hm, hj, fun ℓ hℓ p' hp' => ?_⟩
        obtain ⟨b, π, hb, hπD, hπa, hπb, hinv, hins⟩ := hswap ℓ hℓ
        have hπc : ∀ y ∈ (↑D : Set 𝔸), π y = y := fun y hy => hπD y (Finset.mem_coe.1 hy)
        have hVπ : π • V = V := smul_eq_of_fixes_supp fun y hy => hπD y (hV hy)
        have hsub : D ⊆ insert ℓ D := Finset.subset_insert ℓ D
        have hjb : Join p₀ (cell Mem b (LCell.full false Rf)) (π • p') := by
          have := NomSepAlg.join_smul π hp'
          rw [smul_eq_of_fixes_supp fun y hy => hπD y (hp (hr hj hy)), smul_cell, hπa] at this
          have e3 : π • LCell.full false Rf = LCell.full false Rf :=
            LCell.ext rfl rfl (smul_eq_of_fixes_supp fun y hy => hπD y (hRf hy))
          rwa [e3] at this
        have hpp2 : π • π • p' = p' := by
          have h3 := smul_inv_smul π p'
          rwa [hinv] at h3
        exact ⟨Q₀, S₀, s.map π.toEmbedding, hQ', hS', supports_mono hsub hQ,
          supports_mono hsub hS, Tree.supports_sub_of_supports hc hsub (fun σ hσ =>
            hσ ℓ (Finset.mem_coe.2 (Finset.mem_insert_self ℓ D))), hV.trans hsub,
          hz hp' ((hr hj).trans (hp.trans hsub)) (by
            rw [supp_cell]
            exact Finset.insert_subset_insert ℓ hRf),
          ((h b hb _ hjb).proof_smul hE hsem π (Q' := fun _ => Q₀) (Sp' := fun _ => S₀)
            (fun _ _ hy => hQ.smul_mem hπc hy) (fun _ _ hy => hS.smul_mem hπc hy)).proof_cast hins hVπ
            ((Tree.smul_sub_of_supports hc hπc _).trans (congrArg κ hπb)) hpp2⟩
      acquire := fun ℓ κ e => by
        subst e
        obtain ⟨cl, p₀, hh, hj, h⟩ := hF.acquire ℓ κ rfl
        have hcl : supp (cell Mem ℓ cl) ⊆ D := (hr hj).trans hp
        refine ⟨cl, p₀, hh, hj, fun Vl pR hpR p₁ p' h1 h2 => ⟨Q₀, S₀, s, hQ', hS',
          supports_mono (hsub2 pR Vl) hQ, supports_mono (hsub2 pR Vl) hS,
          Tree.supports_sub_of_supports hc (hsub2 pR Vl) (fun _ _ => rfl), hsup pR Vl, ?_,
          (h Vl pR hpR p₁ p' h1 h2).proof_cast (hset pR Vl) rfl rfl rfl⟩⟩
        refine hz h2 (hz h1 ((hl hj).trans (hp.trans (hsub2 pR Vl))) ?_)
          (Finset.subset_union_right.trans Finset.subset_union_left)
        rw [supp_cell] at hcl ⊢
        exact hcl.trans (hsub2 pR Vl)
      release := fun ℓ κ e => by
        subst e
        obtain ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', h⟩ := hF.release ℓ κ rfl
        have hcl : supp (cell Mem ℓ cl) ⊆ D := (hr hj).trans hp
        refine ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', fun p' hp' => ⟨Q₀, S₀, s, hQ', hS', hQ, hS,
          Tree.supports_sub_of_supports hc subset_rfl (fun _ _ => rfl), hV, ?_, h p' hp'⟩⟩
        refine hz hp' ((hr hj').trans ((hl hj).trans hp)) ?_
        rw [supp_cell] at hcl ⊢
        exact hcl
      destroy := fun ℓ κ e => by
        subst e
        obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy ℓ κ rfl
        exact ⟨Rf, p₀, hj, fun Vl pR hpR p' hp' => ⟨Q₀, S₀, s, hQ', hS',
          supports_mono (hsub2 pR Vl) hQ, supports_mono (hsub2 pR Vl) hS,
          Tree.supports_sub_of_supports hc (hsub2 pR Vl) (fun _ _ => rfl), hsup pR Vl,
          hz hp' ((hl hj).trans (hp.trans (hsub2 pR Vl)))
            (Finset.subset_union_right.trans Finset.subset_union_left),
          (h Vl pR hpR p' hp').proof_cast (hset pR Vl) rfl rfl rfl⟩⟩ }

end RAV

end SSA
