module

public import Silmaril.SSA.Krishnaswami.Thread.SegNames.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PiSafeNames.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiDet.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiRo.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiNb.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PiSafeForget.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W}

section Seg

variable {Z : Type u} [Nominal 𝔸 Z]

theorem SegEnd.proof_forget (hE : M.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {D D' : Finset 𝔸}
    {c : Tree S.R Z} {z : Z} {h h' : W} (hx : M.SegEnd D c h D' z h') :
    ∀ s : Finset 𝔸, Supports (↑D : Set 𝔸) c → ∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧
      M.SegEnd (D ∪ s) c h (D'.map π.toEmbedding ∪ s) (π • z) (π • h') := by
  induction hx with
  | ret D z h =>
    intro s _
    refine ⟨1, fun _ _ => rfl, ?_⟩
    rw [one_smul, one_smul, FinPerm.map_eq_of_fixes (π := 1) fun _ _ => rfl]
    exact SegEnd.ret _ _ _
  | @step D D' k v κ h g w w' h₁ h'' B b z hj hstep hd hj' _ ih =>
    intro s hc
    have hBw : Disjoint B (supp w) := by
      obtain ⟨O, -, -, -, hd'⟩ := hstep
      exact hd'
    obtain ⟨ρ, hρ, hρs⟩ := exists_fresh_perm B (D ∪ supp w) s
      (Finset.disjoint_union_right.2 ⟨hd, hBw⟩)
    have hρD : ∀ a ∈ D, ρ a = a := fun a ha => hρ a (Finset.mem_union_left _ ha)
    have hρw : ∀ a ∈ supp w, ρ a = a := fun a ha => hρ a (Finset.mem_union_right _ ha)
    have hρc : ∀ a ∈ (↑D : Set 𝔸), ρ a = a := fun a ha => hρD a (Finset.mem_coe.1 ha)
    have hv : (ρ • v : S.Arg k) = v := supports_arg (Tree.supports_node_act hc) ρ hρc
    have hw : ρ • w = w := smul_eq_of_fixes_supp hρw
    have hg : ρ • g = g := smul_eq_of_fixes_supp fun a ha => hρw a (by
      rw [hW1 _ _ _ hj]
      exact Finset.mem_union_right _ ha)
    have hstep' : M.ActStep ⟨k, v⟩ w (B.map ρ.toEmbedding) (ρ • b) (ρ • w') := by
      have := hstep.smul hE ρ
      rwa [hv, hw] at this
    have hd' : Disjoint (B.map ρ.toEmbedding) (D ∪ s) := by
      refine Finset.disjoint_union_right.2 ⟨?_, hρs⟩
      rw [← FinPerm.map_eq_of_fixes hρD]
      exact (Finset.disjoint_map _).2 hd
    have hj'' : Join (ρ • h₁) g (ρ • w') := by
      have := NomSepAlg.join_smul ρ hj'
      rwa [hg] at this
    have hsub : D ⊆ D ∪ supp w ∪ supp ((b, w') : S.Ret k × W) := fun a ha =>
      Finset.mem_union_left _ (Finset.mem_union_left _ ha)
    have hb : Supports (↑(D ∪ supp w ∪ supp ((b, w') : S.Ret k × W)) : Set 𝔸) b :=
      supports_mono (fun a ha => Finset.mem_union_right _ (by
        rw [supp_prod]
        exact Finset.mem_union_left _ ha)) (supp_supports b)
    obtain ⟨π₁, hπ₁, hrest⟩ := ih (s.map ρ⁻¹.toEmbedding)
      (Tree.supports_sub_of_supports hc hsub hb)
    have hrest' := hrest.smul hE ρ
    have e1 : (D ∪ supp w ∪ supp ((b, w') : S.Ret k × W) ∪ s.map ρ⁻¹.toEmbedding).map
        ρ.toEmbedding = D ∪ s ∪ supp w ∪ supp ((ρ • b, ρ • w') : S.Ret k × W) := by
      have e0 : ρ • ((b, w') : S.Ret k × W) = (ρ • b, ρ • w') := rfl
      rw [Finset.map_union, Finset.map_union, Finset.map_union, FinPerm.map_eq_of_fixes hρD,
        FinPerm.map_eq_of_fixes hρw, map_supp, FinPerm.map_inv_map, e0]
      ext x
      simp only [Finset.mem_union]
      tauto
    have e2 : (D'.map π₁.toEmbedding ∪ s.map ρ⁻¹.toEmbedding).map ρ.toEmbedding =
        D'.map (ρ * π₁).toEmbedding ∪ s := by
      rw [Finset.map_union, FinPerm.map_inv_map]
      congr 1
      ext x
      rw [FinPerm.mem_map, FinPerm.mem_map, FinPerm.mem_map, mul_inv_rev]
      rfl
    rw [e1, e2, Tree.smul_sub_of_supports hc hρc, ← mul_smul, ← mul_smul] at hrest'
    refine ⟨ρ * π₁, fun a ha => ?_, SegEnd.step hj hstep' hd' hj'' hrest'⟩
    show ρ (π₁ a) = a
    rw [hπ₁ a (hsub ha), hρD a ha]

end Seg

variable {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [Nominal 𝔸 X]

section Smul

variable {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D D' : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 W Fml}

omit [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
/-- A relation of safety along equations. -/
private theorem rel_cast {R : SafeRelD 𝔸 S W Fml X} (hr : R Q Sp D c p) (hD : D = D')
    (hc : c = c') (hp : p = p') : R Q Sp D' c' p' := by
  subst hD hc hp
  exact hr

theorem SafeDF.proof_cast {R : SafeRelD 𝔸 S W Fml X} (hF : M.SafeDF sem R Q Sp D c p) (hD : D = D')
    (hc : c = c') (hp : p = p') : M.SafeDF sem R Q Sp D' c' p' := by
  subst hD hc hp
  exact hF

theorem SafeDF.proof_smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {R R' : SafeRelD 𝔸 S W Fml X}
    (hR : ∀ (Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml))
      (D : Finset 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      (∀ D₁ y, y ∈ Q D₁ → π • y ∈ Q' (D₁.map π.toEmbedding)) →
      (∀ D₁ y, y ∈ Sp D₁ → π • y ∈ Sp' (D₁.map π.toEmbedding)) →
      R Q Sp D c p → R' Q' Sp' (D.map π.toEmbedding) (π • c) (π • p))
    (hQ : ∀ D₁ y, y ∈ Q D₁ → π • y ∈ Q' (D₁.map π.toEmbedding))
    (hSp : ∀ D₁ y, y ∈ Sp D₁ → π • y ∈ Sp' (D₁.map π.toEmbedding))
    (hF : M.SafeDF sem R Q Sp D c p) :
    M.SafeDF sem R' Q' Sp' (D.map π.toEmbedding) (π • c) (π • p) := by
  -- the same, stated at the permuted thread
  suffices key : ∀ (D' : Finset 𝔸) (c' : Tree (thrSigF 𝔸 Fml S).R X) (p' : Part 𝔸 W Fml),
      M.SafeDF sem R Q Sp (D'.map π⁻¹.toEmbedding) (π⁻¹ • c') (π⁻¹ • p') →
      M.SafeDF sem R' Q' Sp' D' c' p' from
    key _ _ _ (hF.proof_cast (FinPerm.map_map_inv π D).symm (inv_smul_smul π c).symm
      (inv_smul_smul π p).symm)
  clear hF
  intro D' c' p' hF
  -- the relation on the continuations, at a thread that is the permuted one along equations
  have hR' : ∀ {Q₁ Q₁' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
      {Sp₁ Sp₁' : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D₁ D₂ : Finset 𝔸}
      {c₁ c₂ : Tree (thrSigF 𝔸 Fml S).R X} {p₁ p₂ : Part 𝔸 W Fml},
      (∀ D₁ y, y ∈ Q₁ D₁ → π • y ∈ Q₁' (D₁.map π.toEmbedding)) →
      (∀ D₁ y, y ∈ Sp₁ D₁ → π • y ∈ Sp₁' (D₁.map π.toEmbedding)) →
      R Q₁ Sp₁ D₁ c₁ p₁ → D₁ = D₂.map π⁻¹.toEmbedding → c₁ = π⁻¹ • c₂ → p₁ = π⁻¹ • p₂ →
      R' Q₁' Sp₁' D₂ c₂ p₂ := by
    intro Q₁ Q₁' Sp₁ Sp₁' D₁ D₂ c₁ c₂ p₁ p₂ h1 h2 hr eD ec ep
    subst eD ec ep
    have := hR _ _ _ _ _ _ _ h1 h2 hr
    rwa [FinPerm.map_inv_map, smul_inv_smul, smul_inv_smul] at this
  -- a name that is not known is not known before the permutation
  have hmem : ∀ a, a ∉ D' → π⁻¹ a ∉ D'.map π⁻¹.toEmbedding := fun a ha h' => ha (by
    rw [FinPerm.mem_map, inv_inv, FinPerm.apply_inv_self] at h'
    exact h')
  have hins : ∀ a, insert (π⁻¹ a) (D'.map π⁻¹.toEmbedding) = (insert a D').map π⁻¹.toEmbedding :=
    fun a => by
      rw [Finset.map_insert]
      rfl
  have hun : ∀ {α : Type u} [Nominal 𝔸 α] (x : α),
      D'.map π⁻¹.toEmbedding ∪ supp (π⁻¹ • x) = (D' ∪ supp x).map π⁻¹.toEmbedding := fun x => by
    rw [Finset.map_union, map_supp]
  have hsemi : ∀ (φ : Fml) (q : Part 𝔸 W Fml), q ∈ sem (π • φ) → π⁻¹ • q ∈ sem φ := fun φ q hq => by
    have := hsem π⁻¹ _ q hq
    rwa [inv_smul_smul] at this
  have hjb : ∀ {a b z : Part 𝔸 W Fml}, Join (π • a) b z → Join a (π⁻¹ • b) (π⁻¹ • z) :=
    fun {a b z} h => by
      have := NomSepAlg.join_smul π⁻¹ h
      rwa [inv_smul_smul] at this
  have hjf : ∀ {a b : Part 𝔸 W Fml}, Join a b (π⁻¹ • p') → Join (π • a) (π • b) p' :=
    fun {a b} h => by
      have := NomSepAlg.join_smul π h
      rwa [smul_inv_smul] at this
  exact
    { sup := by
        have := supports_map_smul π hF.sup
        rwa [FinPerm.map_inv_map, smul_inv_smul] at this
      ret := fun x e => by
        have e' : π⁻¹ • c' = Tree.ret (π⁻¹ • x) := by rw [e, Tree.smul_ret]
        have := hQ _ _ (hF.ret _ e')
        rw [FinPerm.map_inv_map] at this
        have e2 : π • ((π⁻¹ • x, π⁻¹ • p') : X × Part 𝔸 W Fml) = (x, p') := by
          show (π • π⁻¹ • x, π • π⁻¹ • p') = _
          rw [smul_inv_smul, smul_inv_smul]
        rwa [e2] at this
      stop := fun κ e => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSigF 𝔸 Fml S).Act)
            fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.smul_inv_node_mk π _ _ κ
        have := hSp _ _ (hF.stop _ e')
        rwa [FinPerm.map_inv_map, smul_inv_smul] at this
      base := fun k v κ e g w hj => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inl k, π⁻¹ • v⟩ : (thrSigF 𝔸 Fml S).Act)
            fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.smul_inv_node_mk π _ _ κ
        have hj' : Join (π⁻¹ • p').1 (π⁻¹ • g) (π⁻¹ • w) := NomSepAlg.join_smul π⁻¹ hj
        obtain ⟨hnf, hst⟩ := hF.base k (π⁻¹ • v) _ e' _ _ hj'
        refine ⟨?_, fun B b w' hstep hd => ?_⟩
        · have := step_smul_ne_none hE π hnf
          rwa [smul_inv_smul, smul_inv_smul] at this
        · obtain ⟨h₀, hj₀, hr⟩ := hst _ _ _ (hstep.smul hE π⁻¹) ((Finset.disjoint_map _).2 hd)
          refine ⟨π • h₀, ?_, hR' hQ hSp hr ?_ ?_ ?_⟩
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
        · have := hsem π _ _ hpc
          rwa [smul_inv_smul] at this
        · refine hR' (Q₁ := fun _ => ∅) (Sp₁ := fun _ => sem (π⁻¹ • Qf))
            (fun _ _ h' => False.elim h') (fun _ y hy => ?_) (h _ (hmem a ha)).1 (hins a) rfl
            (inv_smul_smul π pc).symm
          have := hsem π _ y hy
          rwa [smul_inv_smul] at this
        · have hpp' : Join pp (hdl W (π⁻¹ a) (π⁻¹ • Qf)) (π⁻¹ • pp'') := by
            have := hjb hpp
            rwa [smul_hdl] at this
          refine hR' hQ hSp ((h _ (hmem a ha)).2 _ hpp') (hins a) ?_ rfl
          show π⁻¹ • κ (Sum.inl (π (π⁻¹ a))) = π⁻¹ • κ (Sum.inl a)
          rw [FinPerm.apply_inv_self]
      join := fun a κ e => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inr .join, π⁻¹ a⟩ : (thrSigF 𝔸 Fml S).Act)
            fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.smul_inv_node_mk π _ _ κ
        obtain ⟨Qf, p₀, hj, h⟩ := hF.join _ _ e'
        refine ⟨π • Qf, π • p₀, ?_, fun pq hpq p'' hp'' => ?_⟩
        · have := hjf hj
          rwa [smul_hdl, FinPerm.apply_inv_self] at this
        · exact hR' hQ hSp (h _ (hsemi _ _ hpq) _ (hjb hp'')) (hun pq) rfl rfl
      detach := fun a κ e => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inr .detach, π⁻¹ a⟩ : (thrSigF 𝔸 Fml S).Act)
            fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.smul_inv_node_mk π _ _ κ
        obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach _ _ e'
        refine ⟨π • Qf, π • p₀, ?_, fun pq hpq => ?_,
          hR' hQ hSp h rfl rfl (inv_smul_smul π p₀).symm⟩
        · have := hjf hj
          rwa [smul_hdl, FinPerm.apply_inv_self] at this
        · have := he _ (hsemi _ _ hpq)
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
        · have := hsem π _ _ hm
          rwa [smul_inv_smul] at this
        · have hp₁ : Join p₀ (cell W (π⁻¹ ℓ) (LCell.full false (π⁻¹ • Rf))) (π⁻¹ • p'') := by
            have := hjb hp''
            rwa [smul_cell] at this
          refine hR' hQ hSp (h _ (hmem ℓ hl) _ hp₁) (hins ℓ) ?_ rfl
          show π⁻¹ • κ (π (π⁻¹ ℓ)) = π⁻¹ • κ ℓ
          rw [FinPerm.apply_inv_self]
      acquire := fun ℓ κ e => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inr .acquire, π⁻¹ ℓ⟩ : (thrSigF 𝔸 Fml S).Act)
            fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.smul_inv_node_mk π _ _ κ
        obtain ⟨cl, p₀, hh, hj, h⟩ := hF.acquire _ _ e'
        refine ⟨π • cl, π • p₀, hh, ?_, fun pR hpR p₁ p'' h1 h2 => ?_⟩
        · have := hjf hj
          rwa [smul_cell, FinPerm.apply_inv_self] at this
        · have h1' : Join p₀ (cell W (π⁻¹ ℓ) (cl.setHeld true)) (π⁻¹ • p₁) := by
            have := hjb h1
            rw [smul_cell] at this
            have e3 : π⁻¹ • (π • cl).setHeld true = cl.setHeld true :=
              LCell.ext rfl rfl (inv_smul_smul π cl.fml)
            rwa [e3] at this
          have h2' : Join (π⁻¹ • p₁) (π⁻¹ • pR) (π⁻¹ • p'') := NomSepAlg.join_smul π⁻¹ h2
          exact hR' hQ hSp (h _ (hsemi _ _ hpR) _ _ h1' h2') (hun pR) rfl rfl
      release := fun ℓ κ e => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inr .release, π⁻¹ ℓ⟩ : (thrSigF 𝔸 Fml S).Act)
            fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.smul_inv_node_mk π _ _ κ
        obtain ⟨cl, p₀, pR, p₁, hh, hj, hm, hj', h⟩ := hF.release _ _ e'
        refine ⟨π • cl, π • p₀, π • pR, π • p₁, hh, ?_, hsem π _ _ hm,
          NomSepAlg.join_smul π hj', fun p'' hp'' => ?_⟩
        · have := hjf hj
          rwa [smul_cell, FinPerm.apply_inv_self] at this
        · have hp₁ : Join p₁ (cell W (π⁻¹ ℓ) (cl.setHeld false)) (π⁻¹ • p'') := by
            have := hjb hp''
            rw [smul_cell] at this
            have e3 : π⁻¹ • (π • cl).setHeld false = cl.setHeld false :=
              LCell.ext rfl rfl (inv_smul_smul π cl.fml)
            rwa [e3] at this
          exact hR' hQ hSp (h _ hp₁) rfl rfl rfl
      destroy := fun ℓ κ e => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inr .destroy, π⁻¹ ℓ⟩ : (thrSigF 𝔸 Fml S).Act)
            fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.smul_inv_node_mk π _ _ κ
        obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy _ _ e'
        refine ⟨π • Rf, π • p₀, ?_, fun pR hpR p'' hp'' => ?_⟩
        · have := hjf hj
          rwa [smul_cell, FinPerm.apply_inv_self] at this
        · exact hR' hQ hSp (h _ (hsemi _ _ hpR) _ (hjb hp'')) (hun pR) rfl rfl }

end Smul

theorem SafeDF.proof_forget_thr (hW1 : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {R R' : SafeRelD 𝔸 S W Fml X}
    (hsmul : ∀ (π : FinPerm 𝔸) (Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml))
      (Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸)
      (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      (∀ D₁ y, y ∈ Q D₁ → π • y ∈ Q' (D₁.map π.toEmbedding)) →
      (∀ D₁ y, y ∈ Sp D₁ → π • y ∈ Sp' (D₁.map π.toEmbedding)) →
      R Q Sp D c p → R Q' Sp' (D.map π.toEmbedding) (π • c) (π • p))
    (hR' : ∀ (Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml))
      (Q₀ : Set (X × Part 𝔸 W Fml)) (S₀ : Set (Part 𝔸 W Fml)) (D s : Finset 𝔸)
      (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      (∀ D', namesPost Q₀ D' ⊆ Q' D') → (∀ D', namesStop S₀ D' ⊆ Sp' D') →
      Supports (↑D : Set 𝔸) Q₀ → Supports (↑D : Set 𝔸) S₀ → Supports (↑D : Set 𝔸) c →
      supp p ⊆ D → R (fun _ => Q₀) (fun _ => S₀) (D ∪ s) c p → R' Q' Sp' D c p)
    {Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {Q₀ : Set (X × Part 𝔸 W Fml)} {S₀ : Set (Part 𝔸 W Fml)} {D s : Finset 𝔸}
    {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hQ' : ∀ D', namesPost Q₀ D' ⊆ Q' D') (hS' : ∀ D', namesStop S₀ D' ⊆ Sp' D')
    (hQ : Supports (↑D : Set 𝔸) Q₀) (hS : Supports (↑D : Set 𝔸) S₀)
    (hc : Supports (↑D : Set 𝔸) (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ))
    (hp : supp p ⊆ D)
    (hF : M.SafeDF sem R (fun _ => Q₀) (fun _ => S₀) (D ∪ s)
      (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ) p) :
    M.SafeDF sem R' Q' Sp' D (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ) p := by
  have hW : NomSepAlg.W1 𝔸 (Part 𝔸 W Fml) := part_W1 hW1
  -- the names of the parts of a join
  have hl : ∀ {a b z : Part 𝔸 W Fml}, Join a b z → supp a ⊆ supp z := fun {a b z} h => by
    rw [hW _ _ _ h]
    exact Finset.subset_union_left
  have hr : ∀ {a b z : Part 𝔸 W Fml}, Join a b z → supp b ⊆ supp z := fun {a b z} h => by
    rw [hW _ _ _ h]
    exact Finset.subset_union_right
  have hz : ∀ {a b z : Part 𝔸 W Fml} {E : Finset 𝔸}, Join a b z → supp a ⊆ E → supp b ⊆ E →
      supp z ⊆ E := fun {a b z E} h ha hb => by
    rw [hW _ _ _ h]
    exact Finset.union_subset ha hb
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
  cases k with
  | fork =>
    obtain ⟨P, Qf⟩ : Fml × Fml := v
    obtain ⟨hP, pc, pp, hpc, hj, h⟩ := hF.fork P Qf κ rfl
    have harg : supp (𝔸 := 𝔸) ((P, Qf) : Fml × Fml) ⊆ D :=
      supp_subset (supports_arg (Tree.supports_node_act hc))
    have hQf : supp Qf ⊆ D := fun a ha => harg (by
      rw [supp_prod]
      exact Finset.mem_union_right _ ha)
    refine safeDF_fork hc hP hpc hj fun a ha => ?_
    obtain ⟨b, π, hb, hπD, hπa, hπb, hinv, hins⟩ := hswap a ha
    have hπc : ∀ y ∈ (↑D : Set 𝔸), π y = y := fun y hy => hπD y (Finset.mem_coe.1 hy)
    have hQfπ : π • Qf = Qf := smul_eq_of_fixes_supp fun y hy => hπD y (hQf hy)
    have hsub : D ⊆ insert a D := Finset.subset_insert a D
    obtain ⟨h1, h2⟩ := h b hb
    refine ⟨hR' _ _ ∅ (sem Qf) _ (s.map π.toEmbedding) _ _ (fun _ _ hy => hy.1.elim)
      (fun _ _ hy => hy.1) (supports_set fun _ _ _ h' => h'.elim) ?_
      (Tree.supports_sub_of_supports hc hsub (fun _ _ => rfl)) ((hl hj).trans (hp.trans hsub))
      ?_, fun pp' hpp' => hR' _ _ Q₀ S₀ _ (s.map π.toEmbedding) _ _ hQ' hS'
        (supports_mono hsub hQ) (supports_mono hsub hS)
        (Tree.supports_sub_of_supports hc hsub (fun σ hσ =>
          congrArg Sum.inl (hσ a (Finset.mem_coe.2 (Finset.mem_insert_self a D)))))
        (hz hpp' ((hr hj).trans (hp.trans hsub)) (by
          rw [supp_hdl]
          exact Finset.insert_subset_insert a hQf)) ?_⟩
    · refine supports_set fun σ hσ y hy => ?_
      have := hsem σ Qf y hy
      rwa [smul_eq_of_fixes_supp fun z hz =>
        hσ z (Finset.mem_coe.2 (Finset.mem_insert_of_mem (hQf hz)))] at this
    · exact rel_cast (hsmul π (fun _ => ∅) (fun _ => ∅) _ (fun _ => sem Qf) _ _ _
        (fun _ _ h' => h'.elim) (fun _ y hy => by
          have := hsem π Qf y hy
          rwa [hQfπ] at this) h1) hins (Tree.smul_sub_of_supports hc hπc _)
        (smul_eq_of_fixes_supp fun y hy => hπD y (hp (hl hj hy)))
    · have hjb : Join pp (hdl W b Qf) (π • pp') := by
        have := NomSepAlg.join_smul π hpp'
        rwa [smul_eq_of_fixes_supp fun y hy => hπD y (hp (hr hj hy)), smul_hdl, hπa, hQfπ]
          at this
      have hpp2 : π • π • pp' = pp' := by
        have h3 := smul_inv_smul π pp'
        rwa [hinv] at h3
      exact rel_cast (hsmul π _ (fun _ => Q₀) _ (fun _ => S₀) _ _ _
        (fun _ _ hy => hQ.smul_mem hπc hy) (fun _ _ hy => hS.smul_mem hπc hy) (h2 _ hjb)) hins
        ((Tree.smul_sub_of_supports hc hπc _).trans (congrArg κ (congrArg Sum.inl hπb))) hpp2
  | stop => exact safeDF_stop hc (hS' D ⟨hF.stop κ rfl, hp⟩)
  | join =>
    obtain ⟨Qf, p₀, hj, h⟩ := hF.join v κ rfl
    exact safeDF_join hc hj fun pq hpq p' hp' => hR' _ _ Q₀ S₀ _ s _ _ hQ' hS'
      (supports_mono Finset.subset_union_left hQ) (supports_mono Finset.subset_union_left hS)
      (Tree.supports_sub_of_supports hc Finset.subset_union_left (fun _ _ => rfl))
      (hz hp' ((hl hj).trans (hp.trans Finset.subset_union_left)) Finset.subset_union_right)
      (rel_cast (h pq hpq p' hp') (Finset.union_right_comm D s (supp pq)) rfl rfl)
  | detach =>
    obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach v κ rfl
    exact safeDF_detach hc hj he (hR' _ _ Q₀ S₀ _ s _ _ hQ' hS' hQ hS
      (Tree.supports_sub_of_supports hc subset_rfl (fun _ _ => rfl)) ((hl hj).trans hp) h)
  | newlock =>
    change Fml at v
    obtain ⟨hP, pR, p₀, hm, hj, h⟩ := hF.newlock v κ rfl
    have hRf : supp (𝔸 := 𝔸) (v : Fml) ⊆ D :=
      supp_subset (supports_arg (Tree.supports_node_act hc))
    refine safeDF_newlock hc hP hm hj fun ℓ hℓ p' hp' => ?_
    obtain ⟨b, π, hb, hπD, hπa, hπb, hinv, hins⟩ := hswap ℓ hℓ
    have hπc : ∀ y ∈ (↑D : Set 𝔸), π y = y := fun y hy => hπD y (Finset.mem_coe.1 hy)
    have hsub : D ⊆ insert ℓ D := Finset.subset_insert ℓ D
    have hjb : Join p₀ (cell W b (LCell.full false (v : Fml))) (π • p') := by
      have := NomSepAlg.join_smul π hp'
      rw [smul_eq_of_fixes_supp fun y hy => hπD y (hp (hr hj hy)), smul_cell, hπa] at this
      have e3 : π • LCell.full false (v : Fml) = LCell.full false (v : Fml) :=
        LCell.ext rfl rfl (smul_eq_of_fixes_supp fun y hy => hπD y (hRf hy))
      rwa [e3] at this
    have hpp2 : π • π • p' = p' := by
      have h3 := smul_inv_smul π p'
      rwa [hinv] at h3
    exact hR' _ _ Q₀ S₀ _ (s.map π.toEmbedding) _ _ hQ' hS' (supports_mono hsub hQ)
      (supports_mono hsub hS) (Tree.supports_sub_of_supports hc hsub (fun σ hσ =>
        hσ ℓ (Finset.mem_coe.2 (Finset.mem_insert_self ℓ D))))
      (hz hp' ((hr hj).trans (hp.trans hsub)) (by
        rw [supp_cell]
        exact Finset.insert_subset_insert ℓ hRf))
      (rel_cast (hsmul π _ (fun _ => Q₀) _ (fun _ => S₀) _ _ _
        (fun _ _ hy => hQ.smul_mem hπc hy) (fun _ _ hy => hS.smul_mem hπc hy) (h b hb _ hjb))
        hins ((Tree.smul_sub_of_supports hc hπc _).trans (congrArg κ hπb)) hpp2)
  | acquire =>
    change 𝔸 at v
    obtain ⟨cl, p₀, hh, hj, h⟩ := hF.acquire v κ rfl
    have hcl : supp (cell W v cl) ⊆ D := (hr hj).trans hp
    refine safeDF_acquire hc hh hj fun pR hpR p₁ p' h1 h2 => hR' _ _ Q₀ S₀ _ s _ _ hQ' hS'
      (supports_mono Finset.subset_union_left hQ) (supports_mono Finset.subset_union_left hS)
      (Tree.supports_sub_of_supports hc Finset.subset_union_left (fun _ _ => rfl)) ?_
      (rel_cast (h pR hpR p₁ p' h1 h2) (Finset.union_right_comm D s (supp pR)) rfl rfl)
    refine hz h2 (hz h1 ((hl hj).trans (hp.trans Finset.subset_union_left)) ?_)
      Finset.subset_union_right
    rw [supp_cell] at hcl ⊢
    exact hcl.trans Finset.subset_union_left
  | release =>
    change 𝔸 at v
    obtain ⟨cl, p₀, pR, p₁, hh, hj, hm, hj', h⟩ := hF.release v κ rfl
    have hcl : supp (cell W v cl) ⊆ D := (hr hj).trans hp
    refine safeDF_release hc hh hj hm hj' fun p' hp' => hR' _ _ Q₀ S₀ _ s _ _ hQ' hS' hQ hS
      (Tree.supports_sub_of_supports hc subset_rfl (fun _ _ => rfl)) ?_ (h p' hp')
    refine hz hp' ((hr hj').trans ((hl hj).trans hp)) ?_
    rw [supp_cell] at hcl ⊢
    exact hcl
  | destroy =>
    obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy v κ rfl
    exact safeDF_destroy hc hj fun pR hpR p' hp' => hR' _ _ Q₀ S₀ _ s _ _ hQ' hS'
      (supports_mono Finset.subset_union_left hQ) (supports_mono Finset.subset_union_left hS)
      (Tree.supports_sub_of_supports hc Finset.subset_union_left (fun _ _ => rfl))
      (hz hp' ((hl hj).trans (hp.trans Finset.subset_union_left)) Finset.subset_union_right)
      (rel_cast (h pR hpR p' hp') (Finset.union_right_comm D s (supp pR)) rfl rfl)

variable {Ψ : SegPred M} {gen : (thrSigF 𝔸 Fml S).Act → Part 𝔸 W Fml → Prop}

section PiSmul

variable {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem PiSafe.proof_smul (hE : M.Equivariant) (hN : M.SegNames Ψ)
    (hgen : ∀ (π : FinPerm 𝔸) (a : (thrSigF 𝔸 Fml S).Act) (p : Part 𝔸 W Fml),
      gen a p → gen (π • a) (π • p))
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸)
    (hQ : ∀ D₁ y, y ∈ Q D₁ → π • y ∈ Q' (D₁.map π.toEmbedding))
    (hSp : ∀ D₁ y, y ∈ Sp D₁ → π • y ∈ Sp' (D₁.map π.toEmbedding))
    (hs : M.PiSafe sem Ψ gen Q Sp D c p) :
    M.PiSafe sem Ψ gen Q' Sp' (D.map π.toEmbedding) (π • c) (π • p) := by
  refine PiSafe.coind (fun Q' Sp' D' c' p' => ∃ (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml))
      (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)),
      (∀ D₁ y, y ∈ Q D₁ → π • y ∈ Q' (D₁.map π.toEmbedding)) ∧
      (∀ D₁ y, y ∈ Sp D₁ → π • y ∈ Sp' (D₁.map π.toEmbedding)) ∧
      M.PiSafe sem Ψ gen Q Sp (D'.map π⁻¹.toEmbedding) (π⁻¹ • c') (π⁻¹ • p')) ?_
    ⟨Q, Sp, hQ, hSp, rel_cast hs (FinPerm.map_map_inv π D).symm (inv_smul_smul π c).symm
      (inv_smul_smul π p).symm⟩
  clear hQ hSp hs
  rintro Q' Sp' D' c' p' ⟨Q, Sp, hQ, hSp, hs⟩
  have hF := hs.unfold
  -- an end of the permuted segment is an end of the segment, permuted
  have hend : ∀ {D'' : Finset 𝔸} {e : Tree.End 𝔸 Fml S X} {h' : W},
      M.SegEnd D' (Tree.cut c') p'.1 D'' e h' →
      M.SegEnd (D'.map π⁻¹.toEmbedding) (Tree.cut (π⁻¹ • c')) (π⁻¹ • p').1
        (D''.map π⁻¹.toEmbedding) (π⁻¹ • e) (π⁻¹ • h') := fun hx => by
    have := hx.smul hE π⁻¹
    rwa [Tree.smul_cut] at this
  -- the part at an end
  have hpart : ∀ h' : W, π • ((π⁻¹ • h', (π⁻¹ • p').2) : Part 𝔸 W Fml) = (h', p'.2) :=
    fun h' => by
      show (π • π⁻¹ • h', π • π⁻¹ • p'.2) = _
      rw [smul_inv_smul, smul_inv_smul]
  refine ⟨?_, ?_, fun D'' x h' hx => ?_, fun D'' t h' hx => ?_⟩
  · have := supports_map_smul π hF.sup
    rwa [FinPerm.map_inv_map, smul_inv_smul] at this
  · have := hN.smul π hF.seg
    rw [FinPerm.map_inv_map, Tree.smul_cut, smul_inv_smul] at this
    have e : π • (π⁻¹ • p').1 = p'.1 := smul_inv_smul π p'.1
    rwa [e] at this
  · have hx' := hend hx
    rw [Sum.smul_inl] at hx'
    have := hQ _ _ (hF.exit _ _ _ hx')
    rw [FinPerm.map_inv_map] at this
    have e2 : π • ((π⁻¹ • x, ((π⁻¹ • h', (π⁻¹ • p').2) : Part 𝔸 W Fml)) : X × Part 𝔸 W Fml) =
        (x, (h', p'.2)) := by
      show (π • π⁻¹ • x, π • ((π⁻¹ • h', (π⁻¹ • p').2) : Part 𝔸 W Fml)) = _
      rw [smul_inv_smul, hpart]
    rwa [e2] at this
  · have hx' := hend hx
    rw [Sum.smul_inr] at hx'
    obtain ⟨hg, hn⟩ := hF.node _ _ _ hx'
    refine ⟨fun a κ e => ?_, ?_⟩
    · have e' : (π⁻¹ • t).1 = Tree.node (π⁻¹ • a) fun r => π⁻¹ • κ (π⁻¹⁻¹ • r : _) :=
        (FsTree.smul_val π⁻¹ t).trans ((congrArg (π⁻¹ • ·) e).trans (Tree.smul_node π⁻¹ a κ))
      have := hgen π _ _ (hg _ _ e')
      rwa [smul_inv_smul, hpart] at this
    · exact (hn.proof_smul hE hsem π (fun Q₁ Q₁' Sp₁ Sp₁' D₁ c₁ p₁ h1 h2 hr =>
        Or.inl ⟨Q₁, Sp₁, h1, h2, rel_cast hr (FinPerm.map_map_inv π D₁).symm
          (inv_smul_smul π c₁).symm (inv_smul_smul π p₁).symm⟩) hQ hSp).proof_cast
        (FinPerm.map_inv_map π D'') (by rw [FsTree.smul_val, smul_inv_smul]) (hpart h')

end PiSmul

theorem PiSafe.proof_forget_names (hE : M.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) (hN : M.SegNames Ψ)
    (hgen : ∀ (π : FinPerm 𝔸) (a : (thrSigF 𝔸 Fml S).Act) (p : Part 𝔸 W Fml),
      gen a p → gen (π • a) (π • p))
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Q₀ : Set (X × Part 𝔸 W Fml)} {S₀ : Set (Part 𝔸 W Fml)} {D s : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hQ : Supports (↑D : Set 𝔸) Q₀) (hS : Supports (↑D : Set 𝔸) S₀)
    (hc : Supports (↑D : Set 𝔸) c) (hp : supp p ⊆ D)
    (hs : M.PiSafe sem Ψ gen (fun _ => Q₀) (fun _ => S₀) (D ∪ s) c p) :
    M.PiSafe sem Ψ gen (namesPost Q₀) (namesStop S₀) D c p := by
  refine PiSafe.coind (fun Q' Sp' D c p => ∃ (Q₀ : Set (X × Part 𝔸 W Fml))
      (S₀ : Set (Part 𝔸 W Fml)) (s : Finset 𝔸), (∀ D', namesPost Q₀ D' ⊆ Q' D') ∧
      (∀ D', namesStop S₀ D' ⊆ Sp' D') ∧ Supports (↑D : Set 𝔸) Q₀ ∧ Supports (↑D : Set 𝔸) S₀ ∧
      Supports (↑D : Set 𝔸) c ∧ supp p ⊆ D ∧
      M.PiSafe sem Ψ gen (fun _ => Q₀) (fun _ => S₀) (D ∪ s) c p) ?_
    ⟨Q₀, S₀, s, fun _ => subset_rfl, fun _ => subset_rfl, hQ, hS, hc, hp, hs⟩
  clear hQ hS hc hp hs
  rintro Q' Sp' D c p ⟨Q₀, S₀, s, hQ', hS', hQ, hS, hc, hp, hs⟩
  have hF := hs.unfold
  have hp1 : supp p.1 ⊆ D := fun a ha => hp (by
    rw [show p = (p.1, p.2) from rfl, supp_prod]
    exact Finset.mem_union_left _ ha)
  have hp2 : supp p.2 ⊆ D := fun a ha => hp (by
    rw [show p = (p.1, p.2) from rfl, supp_prod]
    exact Finset.mem_union_right _ ha)
  have hcut : Supports (↑D : Set 𝔸) (Tree.cut c) := Tree.supports_cut hc
  -- at an end the names of the part are known
  have hend : ∀ {D' : Finset 𝔸} {e : Tree.End 𝔸 Fml S X} {h' : W},
      M.SegEnd D (Tree.cut c) p.1 D' e h' → supp ((h', p.2) : Part 𝔸 W Fml) ⊆ D' :=
    fun {D' e h'} hx => by
      rw [supp_prod]
      exact Finset.union_subset (hx.supp_sub hW1 hp1) (hp2.trans hx.subset)
  -- the part at an end, carried back by a permutation that fixes `D`
  have hpart : ∀ {π : FinPerm 𝔸}, (∀ a ∈ D, π a = a) → ∀ h' : W,
      π⁻¹ • ((π • h', p.2) : Part 𝔸 W Fml) = (h', p.2) := fun {π} hπ h' => by
    show (π⁻¹ • π • h', π⁻¹ • p.2) = _
    rw [inv_smul_smul, smul_eq_of_fixes_supp fun a ha =>
      FinPerm.inv_apply_of_fixes (hπ a (hp2 ha))]
  -- `π`-safety is equivariant
  have hpsmul : ∀ (π : FinPerm 𝔸) (Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml))
      (Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸)
      (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      (∀ D₁ y, y ∈ Q D₁ → π • y ∈ Q' (D₁.map π.toEmbedding)) →
      (∀ D₁ y, y ∈ Sp D₁ → π • y ∈ Sp' (D₁.map π.toEmbedding)) →
      M.PiSafe sem Ψ gen Q Sp D c p →
      M.PiSafe sem Ψ gen Q' Sp' (D.map π.toEmbedding) (π • c) (π • p) :=
    fun π _ _ _ _ _ _ _ h1 h2 h3 => h3.proof_smul hE hN hgen hsem π h1 h2
  refine ⟨hc, hN.forget hcut hp1 hF.seg, fun D' x h' hx => ?_, fun D' t h' hx => ?_⟩
  · obtain ⟨π, hπ, hx'⟩ := hx.proof_forget hE hW1 s hcut
    rw [Sum.smul_inl] at hx'
    have hπi : ∀ a ∈ (↑D : Set 𝔸), π⁻¹ a = a := fun a ha =>
      FinPerm.inv_apply_of_fixes (hπ a (Finset.mem_coe.1 ha))
    have := hQ.smul_mem hπi (hF.exit _ _ _ hx')
    have e : π⁻¹ • ((π • x, ((π • h', p.2) : Part 𝔸 W Fml)) : X × Part 𝔸 W Fml) =
        (x, (h', p.2)) := by
      show (π⁻¹ • π • x, π⁻¹ • ((π • h', p.2) : Part 𝔸 W Fml)) = _
      rw [inv_smul_smul, hpart hπ]
    rw [e] at this
    exact hQ' D' ⟨this, hend hx⟩
  · obtain ⟨π, hπ, hx'⟩ := hx.proof_forget hE hW1 s hcut
    rw [Sum.smul_inr] at hx'
    have hπi : ∀ a ∈ (↑D : Set 𝔸), π⁻¹ a = a := fun a ha =>
      FinPerm.inv_apply_of_fixes (hπ a (Finset.mem_coe.1 ha))
    obtain ⟨hg, hn⟩ := hF.node _ _ _ hx'
    refine ⟨fun a κ e => ?_, ?_⟩
    · have e' : (π • t).1 = Tree.node (π • a) fun r => π • κ (π⁻¹ • r : _) :=
        (FsTree.smul_val π t).trans ((congrArg (π • ·) e).trans (Tree.smul_node π a κ))
      have := hgen π⁻¹ _ _ (hg _ _ e')
      rwa [inv_smul_smul, hpart hπ] at this
    · -- the clause of the node, carried back
      have hn' : M.SafeDF sem (M.PiSafe sem Ψ gen) (fun _ => Q₀) (fun _ => S₀)
          (D' ∪ s.map π⁻¹.toEmbedding) t.1 (h', p.2) :=
        (hn.proof_smul hE hsem π⁻¹ (Q' := fun _ => Q₀) (Sp' := fun _ => S₀) (hpsmul π⁻¹)
          (fun _ _ hy => hQ.smul_mem hπi hy) (fun _ _ hy => hS.smul_mem hπi hy)).proof_cast
          (by rw [Finset.map_union, FinPerm.map_map_inv])
          (by rw [FsTree.smul_val, inv_smul_smul]) (hpart hπ h')
      obtain ⟨k, v, κ, ht⟩ := hx.thr_of_cut hc
      have hsup : Supports (↑D' : Set 𝔸) t.1 := fun σ hσ => by
        have h1 := hx.supports hcut σ hσ
        rw [Tree.smul_ret, Sum.smul_inr] at h1
        have h2 := congrArg Subtype.val (Sum.inr.inj (Tree.ret_inj h1))
        rwa [FsTree.smul_val] at h2
      rw [ht] at hn' hsup ⊢
      exact hn'.proof_forget_thr hW1 hsem hpsmul
        (fun Q' Sp' Q₀ S₀ D s c p a1 a2 a3 a4 a5 a6 a7 =>
          Or.inl ⟨Q₀, S₀, s, a1, a2, a3, a4, a5, a6, a7⟩)
        hQ' hS' (supports_mono hx.subset hQ) (supports_mono hx.subset hS) hsup (hend hx)

section Preds

variable {Z : Type u} [Nominal 𝔸 Z]

theorem proof_segNames_ro (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) :
    M.SegNames (psiRo M) where
  smul := fun π _ _ _ hΨ => psiRo_smul hE π hΨ
  forget := fun {Z} _ {D s c h} hc _ hΨ g w hj => by
    obtain ⟨hnf, hag⟩ := hΨ g w hj
    have hcs : Supports (↑(D ∪ supp w) : Set 𝔸) c :=
      hc.mono (Finset.coe_subset.2 Finset.subset_union_left)
    have hws : supp w ⊆ D ∪ supp w := Finset.subset_union_right
    refine ⟨hnf, ?_⟩
    rcases hag with h1 | ⟨x, h1⟩
    · exact Or.inl (h1.forget hE hI hW hcs (fun π _ => Tree.smul_bot π) hws)
    · exact Or.inr ⟨x, h1.forget_ret hE hI hW hcs hws⟩

section Nb

variable {E : Env 𝔸 W}

theorem ARuns.proof_weaken {D : Finset 𝔸} {c c' : Tree S.R Z} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} (r : M.ARuns E D c h q B N c' h' q') :
    ∀ {s : Finset 𝔸}, Disjoint (B ∪ N) s → M.ARuns E (D ∪ s) c h q B N c' h' q' := by
  induction r with
  | refl D c h q => exact fun _ => ARuns.refl _ c h q
  | @step D c c' c'' h h' w w' h'' q q'' B B' N hj hs hj' hd _ ih =>
    intro s hds
    have h1 : Disjoint B s :=
      hds.mono_left (Finset.subset_union_left.trans Finset.subset_union_left)
    have h2 : Disjoint (B' ∪ N) s := hds.mono_left
      (Finset.union_subset_union_left Finset.subset_union_right)
    have := ih h2
    rw [Finset.union_right_comm] at this
    exact ARuns.step hj hs hj' (Finset.disjoint_union_right.2 ⟨hd, h1⟩) this
  | @move D c c'' h w h'' q q' q'' B N N' acc hm hj hd hdh _ ih =>
    intro s hds
    have h1 : Disjoint N s :=
      hds.mono_left (Finset.subset_union_left.trans Finset.subset_union_right)
    have h2 : Disjoint (B ∪ N') s := hds.mono_left
      (Finset.union_subset_union_right Finset.subset_union_right)
    have := ih h2
    rw [Finset.union_right_comm] at this
    exact ARuns.move hm hj (Finset.disjoint_union_right.2 ⟨hd, h1⟩) hdh this

theorem AEnds.proof_anti {D D' : Finset 𝔸} {c : Tree S.R Z} {h : W} {q q' : E.Q}
    (he : M.AEnds E D c h q q') (hD : D' ⊆ D) : M.AEnds E D' c h q q' := by
  rcases he with ⟨B, N, x, h', e⟩ | ⟨B, N, c', h', r, hdv⟩
  · exact Or.inl ⟨B, N, x, h', (e.runs.anti hD).exits rfl⟩
  · exact Or.inr ⟨B, N, c', h', r.anti hD, hdv.anti
      (Finset.union_subset_union_left (Finset.union_subset_union_left hD))⟩

theorem NbAt.proof_forget (hE : M.Equivariant) {D s : Finset 𝔸} {c : Tree S.R Z} {w : W}
    (hc : Supports (↑D : Set 𝔸) c) (hnb : M.NbAt (D ∪ s) c w) : M.NbAt D c w := by
  intro E _ D₁ q q' hD hN hq hfit B N c' h' r
  have hDD : D ⊆ D₁ := Finset.subset_union_left.trans hD
  have hwD : supp w ⊆ D₁ := Finset.subset_union_right.trans hD
  obtain ⟨ρ, hρ, hρd⟩ := exists_fresh_perm (s \ D₁) D₁ (B ∪ N) Finset.sdiff_disjoint
  have hnb' := hnb.smul hE ρ
  rw [hc ρ (fun a ha => hρ a (hDD (Finset.mem_coe.1 ha))),
    smul_eq_of_fixes_supp (fun a ha => hρ a (hwD ha))] at hnb'
  have hsub : (D ∪ s).map ρ.toEmbedding ∪ supp w ⊆ D₁ ∪ (s \ D₁).map ρ.toEmbedding := by
    intro a ha
    rcases Finset.mem_union.1 ha with ha | ha
    · rw [FinPerm.mem_map] at ha
      by_cases h1 : ρ⁻¹ a ∈ D₁
      · have h2 : ρ (ρ⁻¹ a) = ρ⁻¹ a := hρ _ h1
        rw [FinPerm.apply_inv_self] at h2
        rw [h2]
        exact Finset.mem_union_left _ h1
      · refine Finset.mem_union_right _ ?_
        rw [FinPerm.mem_map, Finset.mem_sdiff]
        exact ⟨(Finset.mem_union.1 ha).resolve_left fun h2 => h1 (hDD h2), h1⟩
    · exact Finset.mem_union_left _ (hwD ha)
  exact (hnb' E _ q q' hsub (hN.mono Finset.subset_union_left)
    (hq.mono (Finset.coe_subset.2 Finset.subset_union_left)) hfit B N c' h'
    (r.proof_weaken hρd.symm)).proof_anti Finset.subset_union_left

end Nb

end Preds

end Machine

end SSA
