module

public import Silmaril.SSA.KrishnaswamiCAS.RA.SafeNames.Thms
public import Silmaril.SSA.Krishnaswami599.RA.SafeLaws.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDNames.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafeNames.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type}
  [NomSepAlg 𝔸 Mem] {MR : Machine 𝔸 (S.withView 𝔸) Mem} {Fml : Type} [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 Mem Fml} {X : Type} [Nominal 𝔸 X]

section SmulMap

variable {Q Q' : RPostQ 𝔸 Mem Fml X} {Sp Sp' : RPostS 𝔸 Mem Fml} {D' : Finset 𝔸}
  {V' : RA.View 𝔸} {c' : Tree (thrSigF 𝔸 Fml S).R X} {p' : Part 𝔸 Mem Fml}

theorem RSafeDF.proof_smul_map (hE : MR.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (V : RA.View 𝔸) (p : Part 𝔸 Mem Fml), p ∈ semR φ V →
      π • p ∈ semR (π • φ) (π • V))
    (π : FinPerm 𝔸) {R₀ R : RSafeRel 𝔸 S Mem Fml X}
    (hF : RSafeDF MR semR R₀ Q Sp (D'.map π⁻¹.toEmbedding) (π⁻¹ • V') (π⁻¹ • c') (π⁻¹ • p'))
    (hQ : ∀ y, y ∈ Q (D'.map π⁻¹.toEmbedding) → π • y ∈ Q' D')
    (hSp : ∀ y, y ∈ Sp (D'.map π⁻¹.toEmbedding) → π • y ∈ Sp' D')
    (hmain : ∀ (D₀ : Finset 𝔸) (V₀ : RA.View 𝔸) (c₀ : Tree (thrSigF 𝔸 Fml S).R X)
      (p₀ : Part 𝔸 Mem Fml) (D₁ : Finset 𝔸) (V₁ : RA.View 𝔸)
      (c₁ : Tree (thrSigF 𝔸 Fml S).R X) (p₁ : Part 𝔸 Mem Fml),
      D₀ = D₁.map π⁻¹.toEmbedding → V₀ = π⁻¹ • V₁ → c₀ = π⁻¹ • c₁ → p₀ = π⁻¹ • p₁ →
      R₀ Q Sp D₀ V₀ c₀ p₀ → R Q' Sp' D₁ V₁ c₁ p₁)
    (hchild : ∀ (Qf : Fml) (D₀ : Finset 𝔸) (V₀ : RA.View 𝔸)
      (c₀ : Tree (thrSigF 𝔸 Fml S).R X) (p₀ : Part 𝔸 Mem Fml) (D₁ : Finset 𝔸)
      (V₁ : RA.View 𝔸) (c₁ : Tree (thrSigF 𝔸 Fml S).R X) (p₁ : Part 𝔸 Mem Fml),
      D₀ = D₁.map π⁻¹.toEmbedding → V₀ = π⁻¹ • V₁ → c₀ = π⁻¹ • c₁ → p₀ = π⁻¹ • p₁ →
      R₀ (fun _ => ∅) (stopPost semR (π⁻¹ • Qf)) D₀ V₀ c₀ p₀ →
      R (fun _ => ∅) (stopPost semR Qf) D₁ V₁ c₁ p₁) :
    RSafeDF MR semR R Q' Sp' D' V' c' p' := by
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
        have := hQ _ (hF.ret _ e')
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
        have := hSp _ (hF.stop _ e')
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
        · have := step_smul_ne_none hE π hnf
          rwa [smul_inv_smul, smul_inv_smul, smul_inv_smul] at this
        · obtain ⟨h₀, hj₀, hr⟩ := hst (B.map π⁻¹.toEmbedding) (π⁻¹ • b) (π⁻¹ • V'') (π⁻¹ • m')
            (actStep_smul hE π⁻¹ hstep) ((Finset.disjoint_map _).2 hd)
          refine ⟨π • h₀, ?_, hmain _ _ _ _ _ _ _ _ ?_ rfl ?_ ?_ hr⟩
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
        · have := hP.smul hsem π
          rwa [smul_inv_smul] at this
        · have := hsemf _ _ hpc
          rwa [smul_inv_smul] at this
        · exact hchild Qf _ _ _ _ _ _ _ _ (hins a) rfl rfl (inv_smul_smul π pc).symm
            (h _ (hmem a ha)).1
        · have hpp' : Join pp (hdl Mem (π⁻¹ a) (π⁻¹ • Qf)) (π⁻¹ • pp'') := by
            have := hjb hpp
            rwa [smul_hdl] at this
          refine hmain _ _ _ _ _ _ _ _ (hins a) rfl ?_ rfl ((h _ (hmem a ha)).2 _ hpp')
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
        · exact hmain _ _ _ _ _ _ _ _ (hun pq Va) rfl rfl rfl
            (h _ _ (hsemi _ _ _ hpq) _ (hjb hp''))
      detach := fun a κ e => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inr .detach, π⁻¹ a⟩ : (thrSigF 𝔸 Fml S).Act)
            fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.smul_inv_node_mk π _ _ κ
        obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach _ _ e'
        refine ⟨π • Qf, π • p₀, ?_, fun Va pq hpq => ?_,
          hmain _ _ _ _ _ _ _ _ rfl rfl rfl (inv_smul_smul π p₀).symm h⟩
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
        · have := hP.smul hsem π
          rwa [smul_inv_smul] at this
        · have := hsemf _ _ hm
          rwa [smul_inv_smul] at this
        · have hp₁ : Join p₀ (cell Mem (π⁻¹ ℓ) (LCell.full false (π⁻¹ • Rf))) (π⁻¹ • p'') := by
            have := hjb hp''
            rwa [smul_cell] at this
          refine hmain _ _ _ _ _ _ _ _ (hins ℓ) rfl ?_ rfl (h _ (hmem ℓ hl) _ hp₁)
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
          exact hmain _ _ _ _ _ _ _ _ (hun pR Vl) rfl rfl rfl
            (h _ _ (hsemi _ _ _ hpR) _ _ h1' h2')
      release := fun ℓ κ e => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inr .release, π⁻¹ ℓ⟩ : (thrSigF 𝔸 Fml S).Act)
            fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.smul_inv_node_mk π _ _ κ
        obtain ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', h⟩ := hF.release _ _ e'
        refine ⟨π • cl, π • p₀, π • pR, π • p₁, hh, hpr.smul hsem π, ?_, hsemf _ _ hm,
          NomSepAlg.join_smul π hj', fun p'' hp'' => ?_⟩
        · have := hjf hj
          rwa [smul_cell, FinPerm.apply_inv_self] at this
        · have hp₁ : Join p₁ (cell Mem (π⁻¹ ℓ) (cl.setHeld false)) (π⁻¹ • p'') := by
            have := hjb hp''
            rw [smul_cell] at this
            have e3 : π⁻¹ • (π • cl).setHeld false = cl.setHeld false :=
              LCell.ext rfl rfl (inv_smul_smul π cl.fml)
            rwa [e3] at this
          exact hmain _ _ _ _ _ _ _ _ rfl rfl rfl rfl (h _ hp₁)
      destroy := fun ℓ κ e => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inr .destroy, π⁻¹ ℓ⟩ : (thrSigF 𝔸 Fml S).Act)
            fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.smul_inv_node_mk π _ _ κ
        obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy _ _ e'
        refine ⟨π • Rf, π • p₀, ?_, fun Vl pR hpR p'' hp'' => ?_⟩
        · have := hjf hj
          rwa [smul_cell, FinPerm.apply_inv_self] at this
        · exact hmain _ _ _ _ _ _ _ _ (hun pR Vl) rfl rfl rfl
            (h _ _ (hsemi _ _ _ hpR) _ (hjb hp'')) }

end SmulMap

section Smul

variable {Q Q' : RPostQ 𝔸 Mem Fml X} {Sp Sp' : RPostS 𝔸 Mem Fml} {D D' : Finset 𝔸}
  {V V' : RA.View 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 Mem Fml}

theorem RSafeD.proof_smul_via_map (hE : MR.Equivariant)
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
    ⟨Q, Sp, hQ, hSp, hs.cast (FinPerm.map_map_inv π D).symm (inv_smul_smul π V).symm
      (inv_smul_smul π c).symm (inv_smul_smul π p).symm⟩
  clear hQ hSp hs
  rintro Q' Sp' D' V' c' p' ⟨Q, Sp, hQ, hSp, hs⟩
  exact hs.unfold.proof_smul_map hE hsem π
    (fun y hy => by
      have := hQ _ y hy
      rwa [FinPerm.map_inv_map] at this)
    (fun y hy => by
      have := hSp _ y hy
      rwa [FinPerm.map_inv_map] at this)
    (fun D₀ V₀ c₀ p₀ D₁ V₁ c₁ p₁ eD eV ec ep hr => by
      subst eD eV ec ep
      exact ⟨Q, Sp, hQ, hSp, hr⟩)
    (fun Qf D₀ V₀ c₀ p₀ D₁ V₁ c₁ p₁ eD eV ec ep hr => by
      subst eD eV ec ep
      refine ⟨fun _ => ∅, stopPost semR (π⁻¹ • Qf), fun _ _ h' => False.elim h',
        fun _ y hy => ?_, hr⟩
      have := hsem π _ y.1 y.2 hy
      rwa [smul_inv_smul] at this)

end Smul

section NamesMap

variable {Q : RPostQ 𝔸 Mem Fml X} {Sp : RPostS 𝔸 Mem Fml} {D : Finset 𝔸} {V : RA.View 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}

theorem RSafeDF.proof_names_map (hW1 : NomSepAlg.W1 𝔸 Mem) {R₀ R : RSafeRel 𝔸 S Mem Fml X}
    (hF : RSafeDF MR semR R₀ Q Sp D V c p) (hp : supp p ⊆ D)
    (mk : ∀ (D' : Finset 𝔸) (V' : RA.View 𝔸) (c' : Tree (thrSigF 𝔸 Fml S).R X)
      (p' : Part 𝔸 Mem Fml), supp p' ⊆ D' → R₀ Q Sp D' V' c' p' →
      R (fun D => {y | y ∈ Q D ∧ supp y.2.2 ⊆ D}) (fun D => {y | y ∈ Sp D ∧ supp y.2 ⊆ D})
        D' V' c' p')
    (hchild : ∀ (Qf : Fml) (D' : Finset 𝔸) (V' : RA.View 𝔸)
      (c' : Tree (thrSigF 𝔸 Fml S).R X) (p' : Part 𝔸 Mem Fml),
      R₀ (fun _ => ∅) (stopPost semR Qf) D' V' c' p' →
      R (fun _ => ∅) (stopPost semR Qf) D' V' c' p') :
    RSafeDF MR semR R (fun D => {y | y ∈ Q D ∧ supp y.2.2 ⊆ D})
      (fun D => {y | y ∈ Sp D ∧ supp y.2 ⊆ D}) D V c p := by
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
        exact ⟨hP, pc, pp, hpc, hj, fun a ha => ⟨hchild Qf _ _ _ _ (h a ha).1, fun pp' hpp' =>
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

end NamesMap

section Names

variable {Q : RPostQ 𝔸 Mem Fml X} {Sp : RPostS 𝔸 Mem Fml} {D : Finset 𝔸} {V : RA.View 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}

theorem RSafeD.proof_names_via_map (hW1 : NomSepAlg.W1 𝔸 Mem) (hs : RSafeD MR semR Q Sp D V c p)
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
  exact hs.unfold.proof_names_map hW1 hp
    (fun _ _ _ _ hp' h => Or.inr ⟨Q, Sp, rfl, rfl, hp', h⟩)
    (fun _ _ _ _ _ h => Or.inl h)

end Names

section ForgetMap

variable {Q₀ : Set (X × RA.View 𝔸 × Part 𝔸 Mem Fml)} {S₀ : Set (RA.View 𝔸 × Part 𝔸 Mem Fml)}
  {Q' : RPostQ 𝔸 Mem Fml X} {Sp' : RPostS 𝔸 Mem Fml} {D s : Finset 𝔸} {V : RA.View 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}

theorem RSafeDF.proof_forget_map (hE : MR.Equivariant) (hW1 : NomSepAlg.W1 𝔸 Mem)
    {R₀ R : RSafeRel 𝔸 S Mem Fml X}
    (hF : RSafeDF MR semR R₀ (fun _ => Q₀) (fun _ => S₀) (D ∪ s) V c p)
    (hQ' : namesPostR Q₀ D ⊆ Q' D) (hS' : namesStopR S₀ D ⊆ Sp' D)
    (hc : Supports (↑D : Set 𝔸) c) (hV : supp (𝔸 := 𝔸) V ⊆ D) (hp : supp p ⊆ D)
    (hmain : ∀ (D₁ s₁ : Finset 𝔸) (V₁ : RA.View 𝔸) (c₁ : Tree (thrSigF 𝔸 Fml S).R X)
      (p₁ : Part 𝔸 Mem Fml), D ⊆ D₁ → Supports (↑D₁ : Set 𝔸) c₁ → supp (𝔸 := 𝔸) V₁ ⊆ D₁ →
      supp p₁ ⊆ D₁ → R₀ (fun _ => Q₀) (fun _ => S₀) (D₁ ∪ s₁) V₁ c₁ p₁ → R Q' Sp' D₁ V₁ c₁ p₁)
    (hperm : ∀ σ : FinPerm 𝔸, (∀ a ∈ D, σ a = a) → ∀ (D₀ : Finset 𝔸) (V₀ : RA.View 𝔸)
      (c₀ : Tree (thrSigF 𝔸 Fml S).R X) (p₀ : Part 𝔸 Mem Fml) (D₁ s₁ : Finset 𝔸)
      (V₁ : RA.View 𝔸) (c₁ : Tree (thrSigF 𝔸 Fml S).R X) (p₁ : Part 𝔸 Mem Fml),
      D₀.map σ.toEmbedding = D₁ ∪ s₁ → σ • V₀ = V₁ → σ • c₀ = c₁ → σ • p₀ = p₁ → D ⊆ D₁ →
      Supports (↑D₁ : Set 𝔸) c₁ → supp (𝔸 := 𝔸) V₁ ⊆ D₁ → supp p₁ ⊆ D₁ →
      R₀ (fun _ => Q₀) (fun _ => S₀) D₀ V₀ c₀ p₀ → R Q' Sp' D₁ V₁ c₁ p₁)
    (hchild : ∀ Qf : Fml, supp (𝔸 := 𝔸) Qf ⊆ D → ∀ σ : FinPerm 𝔸, (∀ a ∈ D, σ a = a) →
      ∀ (D₀ : Finset 𝔸) (V₀ : RA.View 𝔸) (c₀ : Tree (thrSigF 𝔸 Fml S).R X)
        (p₀ : Part 𝔸 Mem Fml) (D₁ s₁ : Finset 𝔸) (V₁ : RA.View 𝔸)
        (c₁ : Tree (thrSigF 𝔸 Fml S).R X) (p₁ : Part 𝔸 Mem Fml),
      D₀.map σ.toEmbedding = D₁ ∪ s₁ → σ • V₀ = V₁ → σ • c₀ = c₁ → σ • p₀ = p₁ → D ⊆ D₁ →
      Supports (↑D₁ : Set 𝔸) c₁ → supp (𝔸 := 𝔸) V₁ ⊆ D₁ → supp p₁ ⊆ D₁ →
      R₀ (fun _ => ∅) (stopPost semR Qf) D₀ V₀ c₀ p₀ →
      R (fun _ => ∅) (stopPost semR Qf) D₁ V₁ c₁ p₁) :
    RSafeDF MR semR R Q' Sp' D V c p := by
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
      ret := fun x e => hQ' ⟨hF.ret x e, hp⟩
      stop := fun κ e => hS' ⟨hF.stop κ e, hp⟩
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
          have := actStep_smul hE π hstep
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
        refine ⟨π⁻¹ • h'', hjn, hperm π⁻¹ hiD _ _ _ _ _ (s.map π⁻¹.toEmbedding) _ _ _ hset'
          (inv_smul_smul π V') ((Tree.smul_sub_of_supports hc hiD' _).trans
            (congrArg κ (inv_smul_smul π b))) hpart hsub
          (Tree.supports_sub_of_supports hc hsub hb) hV' ?_ hr''⟩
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
        refine ⟨hchild Qf hQf π hπD _ _ _ _ _ (s.map π.toEmbedding) _ _ _ hins hVπ
          (Tree.smul_sub_of_supports hc hπc _)
          (smul_eq_of_fixes_supp fun y hy => hπD y (hp (hl hj hy))) hsub
          (Tree.supports_sub_of_supports hc hsub (fun _ _ => rfl)) (hV.trans hsub)
          ((hl hj).trans (hp.trans hsub)) h1, fun pp' hpp' => ?_⟩
        have hjb : Join pp (hdl Mem b Qf) (π • pp') := by
          have := NomSepAlg.join_smul π hpp'
          rwa [smul_eq_of_fixes_supp fun y hy => hπD y (hp (hr hj hy)), smul_hdl, hπa, hQfπ]
            at this
        have hpp2 : π • π • pp' = pp' := by
          have h3 := smul_inv_smul π pp'
          rwa [hinv] at h3
        exact hperm π hπD _ _ _ _ _ (s.map π.toEmbedding) _ _ _ hins hVπ
          ((Tree.smul_sub_of_supports hc hπc _).trans (congrArg κ (congrArg Sum.inl hπb))) hpp2
          hsub (Tree.supports_sub_of_supports hc hsub (fun σ hσ =>
            congrArg Sum.inl (hσ a (Finset.mem_coe.2 (Finset.mem_insert_self a D)))))
          (hV.trans hsub) (hz hpp' ((hr hj).trans (hp.trans hsub)) (by
            rw [supp_hdl]
            exact Finset.insert_subset_insert a hQf)) (h2 _ hjb)
      join := fun a κ e => by
        subst e
        obtain ⟨Qf, p₀, hj, h⟩ := hF.join a κ rfl
        exact ⟨Qf, p₀, hj, fun Va pq hpq p' hp' => hmain _ s _ _ _ (hsub2 pq Va)
          (Tree.supports_sub_of_supports hc (hsub2 pq Va) (fun _ _ => rfl)) (hsup pq Va)
          (hz hp' ((hl hj).trans (hp.trans (hsub2 pq Va)))
            (Finset.subset_union_right.trans Finset.subset_union_left))
          (by rw [← hset pq Va]; exact h Va pq hpq p' hp')⟩
      detach := fun a κ e => by
        subst e
        obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach a κ rfl
        exact ⟨Qf, p₀, hj, he, hmain D s _ _ _ subset_rfl
          (Tree.supports_sub_of_supports hc subset_rfl (fun _ _ => rfl)) hV ((hl hj).trans hp) h⟩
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
        exact hperm π hπD _ _ _ _ _ (s.map π.toEmbedding) _ _ _ hins hVπ
          ((Tree.smul_sub_of_supports hc hπc _).trans (congrArg κ hπb)) hpp2 hsub
          (Tree.supports_sub_of_supports hc hsub (fun σ hσ =>
            hσ ℓ (Finset.mem_coe.2 (Finset.mem_insert_self ℓ D)))) (hV.trans hsub)
          (hz hp' ((hr hj).trans (hp.trans hsub)) (by
            rw [supp_cell]
            exact Finset.insert_subset_insert ℓ hRf)) (h b hb _ hjb)
      acquire := fun ℓ κ e => by
        subst e
        obtain ⟨cl, p₀, hh, hj, h⟩ := hF.acquire ℓ κ rfl
        have hcl : supp (cell Mem ℓ cl) ⊆ D := (hr hj).trans hp
        refine ⟨cl, p₀, hh, hj, fun Vl pR hpR p₁ p' h1 h2 => hmain _ s _ _ _ (hsub2 pR Vl)
          (Tree.supports_sub_of_supports hc (hsub2 pR Vl) (fun _ _ => rfl)) (hsup pR Vl) ?_
          (by rw [← hset pR Vl]; exact h Vl pR hpR p₁ p' h1 h2)⟩
        refine hz h2 (hz h1 ((hl hj).trans (hp.trans (hsub2 pR Vl))) ?_)
          (Finset.subset_union_right.trans Finset.subset_union_left)
        rw [supp_cell] at hcl ⊢
        exact hcl.trans (hsub2 pR Vl)
      release := fun ℓ κ e => by
        subst e
        obtain ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', h⟩ := hF.release ℓ κ rfl
        have hcl : supp (cell Mem ℓ cl) ⊆ D := (hr hj).trans hp
        refine ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', fun p' hp' => hmain D s _ _ _ subset_rfl
          (Tree.supports_sub_of_supports hc subset_rfl (fun _ _ => rfl)) hV ?_ (h p' hp')⟩
        refine hz hp' ((hr hj').trans ((hl hj).trans hp)) ?_
        rw [supp_cell] at hcl ⊢
        exact hcl
      destroy := fun ℓ κ e => by
        subst e
        obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy ℓ κ rfl
        exact ⟨Rf, p₀, hj, fun Vl pR hpR p' hp' => hmain _ s _ _ _ (hsub2 pR Vl)
          (Tree.supports_sub_of_supports hc (hsub2 pR Vl) (fun _ _ => rfl)) (hsup pR Vl)
          (hz hp' ((hl hj).trans (hp.trans (hsub2 pR Vl)))
            (Finset.subset_union_right.trans Finset.subset_union_left))
          (by rw [← hset pR Vl]; exact h Vl pR hpR p' hp')⟩ }

end ForgetMap

theorem RSafeD.proof_forget_names_via_map (hE : MR.Equivariant) (hW1 : NomSepAlg.W1 𝔸 Mem)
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
  exact hs.unfold.proof_forget_map hE hW1 (hQ' D) (hS' D) hc hV hp
    (fun D₁ s₁ V₁ c₁ p₁ hsub hc₁ hV₁ hp₁ hr => ⟨Q₀, S₀, s₁, hQ', hS',
      supports_mono hsub hQ, supports_mono hsub hS, hc₁, hV₁, hp₁, hr⟩)
    (fun σ hσ D₀ V₀ c₀ p₀ D₁ s₁ V₁ c₁ p₁ eD eV ec ep hsub hc₁ hV₁ hp₁ hr => by
      have hσc : ∀ a ∈ (↑D : Set 𝔸), σ a = a := fun a ha => hσ a (Finset.mem_coe.1 ha)
      exact ⟨Q₀, S₀, s₁, hQ', hS', supports_mono hsub hQ, supports_mono hsub hS, hc₁, hV₁,
        hp₁, (hr.proof_smul_via_map hE hsem σ (Q' := fun _ => Q₀) (Sp' := fun _ => S₀)
          (fun _ _ hy => hQ.smul_mem hσc hy) (fun _ _ hy => hS.smul_mem hσc hy)).cast
          eD eV ec ep⟩)
    (fun Qf hQf σ hσ D₀ V₀ c₀ p₀ D₁ s₁ V₁ c₁ p₁ eD eV ec ep hsub hc₁ hV₁ hp₁ hr => by
      have hQfσ : σ • Qf = Qf := smul_eq_of_fixes_supp fun y hy => hσ y (hQf hy)
      refine ⟨∅, {y | y.2 ∈ semR Qf y.1}, s₁, fun _ _ hy => hy.1.elim, fun _ _ hy => hy.1,
        supports_set fun _ _ _ h' => h'.elim, ?_, hc₁, hV₁, hp₁,
        (hr.proof_smul_via_map hE hsem σ (Q' := fun _ => ∅)
          (Sp' := fun _ => {y | y.2 ∈ semR Qf y.1}) (fun _ _ h' => False.elim h')
          (fun _ y hy => by
            have := hsem σ Qf y.1 y.2 hy
            rwa [hQfσ] at this)).cast eD eV ec ep⟩
      refine supports_set fun τ hτ y hy => ?_
      have := hsem τ Qf y.1 y.2 hy
      rwa [smul_eq_of_fixes_supp fun z hz =>
        hτ z (Finset.mem_coe.2 (hsub (hQf hz)))] at this)

end RAV

end SSA
