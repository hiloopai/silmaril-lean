module

public import Silmaril.SSA.Krishnaswami.Thread.SafeDNames.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/SafeDNames.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

section Supp

variable {𝔸 : Type*} {α : Type*} [MulAction (FinPerm 𝔸) α]

theorem proof_supports_map_smul (π : FinPerm 𝔸) {D : Finset 𝔸} {x : α}
    (h : Supports (↑D : Set 𝔸) x) : Supports (↑(D.map π.toEmbedding) : Set 𝔸) (π • x) := by
  intro σ hσ
  have h1 := h (π⁻¹ * σ * π) fun a ha => by
    have h2 : σ (π a) = π a := hσ (π a) (by
      rw [Finset.mem_coe, FinPerm.mem_map, FinPerm.inv_apply_self]
      exact Finset.mem_coe.1 ha)
    show π⁻¹ (σ (π a)) = a
    rw [h2, FinPerm.inv_apply_self]
  rw [mul_smul, mul_smul] at h1
  exact inv_smul_eq_iff.1 h1

end Supp

namespace Tree

variable {𝔸 : Type u} {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} [Nominal 𝔸 X]

theorem proof_smul_node_mk (π : FinPerm 𝔸) (k : S.Kind) (v : S.Arg k) (κ : S.Ret k → Tree S.R X) :
    π • node (R := S.R) ⟨k, v⟩ κ = node (R := S.R) ⟨k, π • v⟩ fun r => π • κ (π⁻¹ • r) :=
  smul_node π (⟨k, v⟩ : S.Act) κ

theorem proof_smul_inv_node_mk (π : FinPerm 𝔸) (k : S.Kind) (v : S.Arg k) (κ : S.Ret k → Tree S.R X) :
    π⁻¹ • node (R := S.R) ⟨k, v⟩ κ = node (R := S.R) ⟨k, π⁻¹ • v⟩ fun r => π⁻¹ • κ (π • r) := by
  have := proof_smul_node_mk π⁻¹ k v κ
  rwa [inv_inv] at this

theorem proof_smul_sub_of_supports {s : Set 𝔸} {k : S.Kind} {v : S.Arg k} {κ : S.Ret k → Tree S.R X}
    (h : Supports s (node (R := S.R) ⟨k, v⟩ κ)) {σ : FinPerm 𝔸} (hσ : ∀ a ∈ s, σ a = a)
    (r : S.Ret k) : σ • κ r = κ (σ • r) := by
  have h1 := h σ hσ
  rw [proof_smul_node_mk] at h1
  have h2 := congrFun (node_mk_inj h1).2 (σ • r)
  rwa [inv_smul_smul] at h2

theorem proof_supports_sub_of_supports {D D₁ : Finset 𝔸} {k : S.Kind} {v : S.Arg k}
    {κ : S.Ret k → Tree S.R X} (h : Supports (↑D : Set 𝔸) (node (R := S.R) ⟨k, v⟩ κ))
    (hD : D ⊆ D₁) {r : S.Ret k} (hr : Supports (↑D₁ : Set 𝔸) r) :
    Supports (↑D₁ : Set 𝔸) (κ r) := fun σ hσ => by
  rw [proof_smul_sub_of_supports h (fun a ha => hσ a (Finset.mem_coe.2 (hD (Finset.mem_coe.1 ha)))),
    hr σ hσ]

end Tree

section Precise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
  [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}

theorem Precise.proof_smul
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {P : Fml} (h : Precise sem P) : Precise sem (π • P) := by
  intro z p p' hp hp' hs hs'
  have h1 : π⁻¹ • p ∈ sem P := by
    have := hsem π⁻¹ _ p hp
    rwa [inv_smul_smul] at this
  have h2 : π⁻¹ • p' ∈ sem P := by
    have := hsem π⁻¹ _ p' hp'
    rwa [inv_smul_smul] at this
  obtain ⟨r, hr⟩ := hs
  obtain ⟨r', hr'⟩ := hs'
  have h3 := h (π⁻¹ • z) _ _ h1 h2 ⟨π⁻¹ • r, NomSepAlg.join_smul π⁻¹ hr⟩
    ⟨π⁻¹ • r', NomSepAlg.join_smul π⁻¹ hr'⟩
  exact MulAction.injective π⁻¹ h3

end Precise

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [Nominal 𝔸 X]

theorem proof_step_smul_ne_none (hE : M.Equivariant) (π : FinPerm 𝔸) {k : S.Kind} {v : S.Arg k}
    {w : W} (h : M.step ⟨k, v⟩ w ≠ none) : M.step ⟨k, π • v⟩ (π • w) ≠ none := by
  have h1 : M.step ⟨k, π • v⟩ (π • w) = (M.step ⟨k, v⟩ w).map fun O => (π • ·) '' O :=
    hE π ⟨k, v⟩ w
  cases hs : M.step ⟨k, v⟩ w with
  | none => exact (h hs).elim
  | some O =>
    rw [hs] at h1
    rw [h1]
    exact Option.some_ne_none _

theorem ActStep.proof_smul (hE : M.Equivariant) (π : FinPerm 𝔸) {k : S.Kind} {v : S.Arg k} {w : W}
    {B : Finset 𝔸} {b : S.Ret k} {w' : W} (h : M.ActStep ⟨k, v⟩ w B b w') :
    M.ActStep ⟨k, π • v⟩ (π • w) (B.map π.toEmbedding) (π • b) (π • w') := by
  obtain ⟨O, hO, hm, hB, hd⟩ := h
  refine ⟨(π • ·) '' O, ?_, ⟨_, hm, rfl⟩, ?_, ?_⟩
  · have h1 : M.step ⟨k, π • v⟩ (π • w) = (M.step ⟨k, v⟩ w).map fun O => (π • ·) '' O :=
      hE π ⟨k, v⟩ w
    rw [hO] at h1
    exact h1
  · show B.map π.toEmbedding ⊆ supp (π • ((b, w') : S.Ret k × W))
    rw [← map_supp]
    exact Finset.map_subset_map.2 hB
  · rw [← map_supp]
    exact (Finset.disjoint_map _).2 hd

section Smul

variable {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D D' : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 W Fml}

theorem SafeD.proof_cast (hs : M.SafeD sem Q Sp D c p) (hD : D = D') (hc : c = c') (hp : p = p') :
    M.SafeD sem Q Sp D' c' p' := by
  subst hD hc hp
  exact hs

theorem SafeD.proof_smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸)
    (hQ : ∀ D₁ y, y ∈ Q D₁ → π • y ∈ Q' (D₁.map π.toEmbedding))
    (hSp : ∀ D₁ y, y ∈ Sp D₁ → π • y ∈ Sp' (D₁.map π.toEmbedding))
    (hs : M.SafeD sem Q Sp D c p) :
    M.SafeD sem Q' Sp' (D.map π.toEmbedding) (π • c) (π • p) := by
  refine ⟨fun Q' Sp' D' c' p' => ∃ (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml))
      (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)),
      (∀ D₁ y, y ∈ Q D₁ → π • y ∈ Q' (D₁.map π.toEmbedding)) ∧
      (∀ D₁ y, y ∈ Sp D₁ → π • y ∈ Sp' (D₁.map π.toEmbedding)) ∧
      M.SafeD sem Q Sp (D'.map π⁻¹.toEmbedding) (π⁻¹ • c') (π⁻¹ • p'),
    ⟨Q, Sp, hQ, hSp, hs.proof_cast (FinPerm.map_map_inv π D).symm (inv_smul_smul π c).symm
      (inv_smul_smul π p).symm⟩, ?_⟩
  clear hQ hSp hs
  rintro Q' Sp' D' c' p' ⟨Q, Sp, hQ, hSp, hs⟩
  have hF := hs.unfold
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
        have := proof_supports_map_smul π hF.sup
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
          exact Tree.proof_smul_inv_node_mk π _ _ κ
        have := hSp _ _ (hF.stop _ e')
        rwa [FinPerm.map_inv_map, smul_inv_smul] at this
      base := fun k v κ e g w hj => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inl k, π⁻¹ • v⟩ : (thrSigF 𝔸 Fml S).Act)
            fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.proof_smul_inv_node_mk π _ _ κ
        have hj' : Join (π⁻¹ • p').1 (π⁻¹ • g) (π⁻¹ • w) := NomSepAlg.join_smul π⁻¹ hj
        obtain ⟨hnf, hst⟩ := hF.base k (π⁻¹ • v) _ e' _ _ hj'
        refine ⟨?_, fun B b w' hstep hd => ?_⟩
        · have := proof_step_smul_ne_none hE π hnf
          rwa [smul_inv_smul, smul_inv_smul] at this
        · obtain ⟨h₀, hj₀, hr⟩ := hst _ _ _ (hstep.proof_smul hE π⁻¹) ((Finset.disjoint_map _).2 hd)
          refine ⟨π • h₀, ?_, Q, Sp, hQ, hSp, hr.proof_cast ?_ ?_ ?_⟩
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
          exact Tree.proof_smul_inv_node_mk π _ _ κ
        obtain ⟨hP, pc, pp, hpc, hj, h⟩ := hF.fork _ _ _ e'
        refine ⟨?_, π • pc, π • pp, ?_, hjf hj, fun a ha => ⟨?_, fun pp'' hpp => ?_⟩⟩
        · have := hP.proof_smul hsem π
          rwa [smul_inv_smul] at this
        · have := hsem π _ _ hpc
          rwa [smul_inv_smul] at this
        · refine ⟨fun _ => ∅, fun _ => sem (π⁻¹ • Qf), fun _ _ h' => False.elim h',
            fun _ y hy => ?_, ((h _ (hmem a ha)).1).proof_cast (hins a) rfl (inv_smul_smul π pc).symm⟩
          have := hsem π _ y hy
          rwa [smul_inv_smul] at this
        · have hpp' : Join pp (hdl W (π⁻¹ a) (π⁻¹ • Qf)) (π⁻¹ • pp'') := by
            have := hjb hpp
            rwa [smul_hdl] at this
          refine ⟨Q, Sp, hQ, hSp, ((h _ (hmem a ha)).2 _ hpp').proof_cast (hins a) ?_ rfl⟩
          show π⁻¹ • κ (Sum.inl (π (π⁻¹ a))) = π⁻¹ • κ (Sum.inl a)
          rw [FinPerm.apply_inv_self]
      join := fun a κ e => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inr .join, π⁻¹ a⟩ : (thrSigF 𝔸 Fml S).Act)
            fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.proof_smul_inv_node_mk π _ _ κ
        obtain ⟨Qf, p₀, hj, h⟩ := hF.join _ _ e'
        refine ⟨π • Qf, π • p₀, ?_, fun pq hpq p'' hp'' => ?_⟩
        · have := hjf hj
          rwa [smul_hdl, FinPerm.apply_inv_self] at this
        · exact ⟨Q, Sp, hQ, hSp, (h _ (hsemi _ _ hpq) _ (hjb hp'')).proof_cast (hun pq) rfl rfl⟩
      detach := fun a κ e => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inr .detach, π⁻¹ a⟩ : (thrSigF 𝔸 Fml S).Act)
            fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.proof_smul_inv_node_mk π _ _ κ
        obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach _ _ e'
        refine ⟨π • Qf, π • p₀, ?_, fun pq hpq => ?_,
          Q, Sp, hQ, hSp, h.proof_cast rfl rfl (inv_smul_smul π p₀).symm⟩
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
          exact Tree.proof_smul_inv_node_mk π _ _ κ
        obtain ⟨hP, pR, p₀, hm, hj, h⟩ := hF.newlock _ _ e'
        refine ⟨?_, π • pR, π • p₀, ?_, hjf hj, fun ℓ hl p'' hp'' => ?_⟩
        · have := hP.proof_smul hsem π
          rwa [smul_inv_smul] at this
        · have := hsem π _ _ hm
          rwa [smul_inv_smul] at this
        · have hp₁ : Join p₀ (cell W (π⁻¹ ℓ) (LCell.full false (π⁻¹ • Rf))) (π⁻¹ • p'') := by
            have := hjb hp''
            rwa [smul_cell] at this
          refine ⟨Q, Sp, hQ, hSp, (h _ (hmem ℓ hl) _ hp₁).proof_cast (hins ℓ) ?_ rfl⟩
          show π⁻¹ • κ (π (π⁻¹ ℓ)) = π⁻¹ • κ ℓ
          rw [FinPerm.apply_inv_self]
      acquire := fun ℓ κ e => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inr .acquire, π⁻¹ ℓ⟩ : (thrSigF 𝔸 Fml S).Act)
            fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.proof_smul_inv_node_mk π _ _ κ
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
          exact ⟨Q, Sp, hQ, hSp,
            (h _ (hsemi _ _ hpR) _ _ h1' h2').proof_cast (hun pR) rfl rfl⟩
      release := fun ℓ κ e => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inr .release, π⁻¹ ℓ⟩ : (thrSigF 𝔸 Fml S).Act)
            fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.proof_smul_inv_node_mk π _ _ κ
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
          exact ⟨Q, Sp, hQ, hSp, (h _ hp₁).proof_cast rfl rfl rfl⟩
      destroy := fun ℓ κ e => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inr .destroy, π⁻¹ ℓ⟩ : (thrSigF 𝔸 Fml S).Act)
            fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.proof_smul_inv_node_mk π _ _ κ
        obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy _ _ e'
        refine ⟨π • Rf, π • p₀, ?_, fun pR hpR p'' hp'' => ?_⟩
        · have := hjf hj
          rwa [smul_cell, FinPerm.apply_inv_self] at this
        · exact ⟨Q, Sp, hQ, hSp, (h _ (hsemi _ _ hpR) _ (hjb hp'')).proof_cast (hun pR) rfl rfl⟩ }

theorem SafeD.proof_smul_image (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (hs : M.SafeD sem Q Sp D c p) :
    M.SafeD sem (fun D' => π • Q (D'.map π⁻¹.toEmbedding))
      (fun D' => π • Sp (D'.map π⁻¹.toEmbedding)) (D.map π.toEmbedding) (π • c) (π • p) :=
  hs.proof_smul hE hsem π
    (fun D₁ y hy => by
      show π • y ∈ π • Q ((D₁.map π.toEmbedding).map π⁻¹.toEmbedding)
      rw [FinPerm.map_map_inv]
      exact Set.smul_mem_smul_set hy)
    (fun D₁ y hy => by
      show π • y ∈ π • Sp ((D₁.map π.toEmbedding).map π⁻¹.toEmbedding)
      rw [FinPerm.map_map_inv]
      exact Set.smul_mem_smul_set hy)

end Smul

theorem SafeD.proof_forget_names (hE : M.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Q₀ : Set (X × Part 𝔸 W Fml)} {S₀ : Set (Part 𝔸 W Fml)} {D s : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hQ : Supports (↑D : Set 𝔸) Q₀) (hS : Supports (↑D : Set 𝔸) S₀)
    (hc : Supports (↑D : Set 𝔸) c) (hp : supp p ⊆ D)
    (hs : M.SafeD sem (fun _ => Q₀) (fun _ => S₀) (D ∪ s) c p) :
    M.SafeD sem (namesPost Q₀) (namesStop S₀) D c p := by
  refine ⟨fun Q' Sp' D c p => ∃ (Q₀ : Set (X × Part 𝔸 W Fml)) (S₀ : Set (Part 𝔸 W Fml))
      (s : Finset 𝔸), (∀ D', namesPost Q₀ D' ⊆ Q' D') ∧ (∀ D', namesStop S₀ D' ⊆ Sp' D') ∧
      Supports (↑D : Set 𝔸) Q₀ ∧ Supports (↑D : Set 𝔸) S₀ ∧ Supports (↑D : Set 𝔸) c ∧
      supp p ⊆ D ∧ M.SafeD sem (fun _ => Q₀) (fun _ => S₀) (D ∪ s) c p,
    ⟨Q₀, S₀, s, fun _ => subset_rfl, fun _ => subset_rfl, hQ, hS, hc, hp, hs⟩, ?_⟩
  clear hQ hS hc hp hs
  rintro Q' Sp' D c p ⟨Q₀, S₀, s, hQ', hS', hQ, hS, hc, hp, hs⟩
  have hF := hs.unfold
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
  exact
    { sup := hc
      ret := fun x e => hQ' D ⟨hF.ret x e, hp⟩
      stop := fun κ e => hS' D ⟨hF.stop κ e, hp⟩
      base := fun k v κ e g w hj => by
        subst e
        obtain ⟨hnf, hst⟩ := hF.base k v κ rfl g w hj
        refine ⟨hnf, fun B b w' hstep hd => ?_⟩
        have hBw : Disjoint B (supp w) := by
          obtain ⟨O, -, -, -, hd'⟩ := hstep
          exact hd'
        obtain ⟨π, hπ, hπs⟩ := exists_fresh_perm B (D ∪ supp w) s
          (Finset.disjoint_union_right.2 ⟨hd, hBw⟩)
        have hπD : ∀ a ∈ D, π a = a := fun a ha => hπ a (Finset.mem_union_left _ ha)
        have hπw : ∀ a ∈ supp w, π a = a := fun a ha => hπ a (Finset.mem_union_right _ ha)
        have hiD : ∀ a ∈ D, π⁻¹ a = a := fun a ha => FinPerm.inv_apply_of_fixes (hπD a ha)
        have hiw : ∀ a ∈ supp w, π⁻¹ a = a := fun a ha => FinPerm.inv_apply_of_fixes (hπw a ha)
        have hiD' : ∀ a ∈ (↑D : Set 𝔸), π⁻¹ a = a := fun a ha => hiD a (Finset.mem_coe.1 ha)
        have hv : (π • v : S.Arg k) = v :=
          supports_arg (Tree.supports_node_act hc) π fun a ha => hπD a (Finset.mem_coe.1 ha)
        have hw : π • w = w := smul_eq_of_fixes_supp hπw
        have hstep' : M.ActStep ⟨k, v⟩ w (B.map π.toEmbedding) (π • b) (π • w') := by
          have := hstep.proof_smul hE π
          rwa [hv, hw] at this
        have hd' : Disjoint (B.map π.toEmbedding) (D ∪ s) := by
          refine Finset.disjoint_union_right.2 ⟨?_, hπs⟩
          rw [← FinPerm.map_eq_of_fixes hπD]
          exact (Finset.disjoint_map _).2 hd
        obtain ⟨h'', hj'', hr''⟩ := hst _ _ _ hstep' hd'
        have hg : π⁻¹ • g = g := smul_eq_of_fixes_supp fun a ha => hiw a (by
          rw [hW1 _ _ _ hj]
          exact Finset.mem_union_right _ ha)
        have hjn : Join (π⁻¹ • h'') g w' := by
          have := NomSepAlg.join_smul π⁻¹ hj''
          rwa [hg, inv_smul_smul] at this
        have hpi : π⁻¹ • p = p := smul_eq_of_fixes_supp fun a ha => hiD a (hp ha)
        have hset : (D ∪ s ∪ supp w ∪ supp ((π • b, π • w') : S.Ret k × W)).map π⁻¹.toEmbedding
            = D ∪ supp w ∪ supp ((b, w') : S.Ret k × W) ∪ s.map π⁻¹.toEmbedding := by
          have e1 : π⁻¹ • ((π • b, π • w') : S.Ret k × W) = (b, w') := by
            show (π⁻¹ • π • b, π⁻¹ • π • w') = _
            rw [inv_smul_smul, inv_smul_smul]
          rw [Finset.map_union, Finset.map_union, Finset.map_union, FinPerm.map_eq_of_fixes hiD,
            FinPerm.map_eq_of_fixes hiw, map_supp, e1]
          ext x
          simp only [Finset.mem_union]
          tauto
        have hsub : D ⊆ D ∪ supp w ∪ supp ((b, w') : S.Ret k × W) := fun a ha =>
          Finset.mem_union_left _ (Finset.mem_union_left _ ha)
        have hb : Supports (↑(D ∪ supp w ∪ supp ((b, w') : S.Ret k × W)) : Set 𝔸) b :=
          supports_mono (fun a ha => Finset.mem_union_right _ (by
            rw [supp_prod]
            exact Finset.mem_union_left _ ha)) (supp_supports b)
        have hpart : π⁻¹ • ((h'', p.2) : Part 𝔸 W Fml) = (π⁻¹ • h'', p.2) :=
          Prod.ext rfl (show π⁻¹ • p.2 = p.2 from congrArg Prod.snd hpi)
        have hsm := hr''.proof_smul hE hsem π⁻¹ (Q' := fun _ => Q₀) (Sp' := fun _ => S₀)
          (fun _ _ hy => hQ.smul_mem hiD' hy) (fun _ _ hy => hS.smul_mem hiD' hy)
        refine ⟨π⁻¹ • h'', hjn, Q₀, S₀, s.map π⁻¹.toEmbedding, hQ', hS', supports_mono hsub hQ,
          supports_mono hsub hS, Tree.proof_supports_sub_of_supports hc hsub hb, ?_,
          hsm.proof_cast hset ((Tree.proof_smul_sub_of_supports hc hiD' _).trans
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
          supp_subset (supports_arg (Tree.supports_node_act hc))
        have hQf : supp Qf ⊆ D := fun a ha => harg (by
          rw [supp_prod]
          exact Finset.mem_union_right _ ha)
        refine ⟨hP, pc, pp, hpc, hj, fun a ha => ?_⟩
        obtain ⟨b, π, hb, hπD, hπa, hπb, hinv, hins⟩ := hswap a ha
        have hπc : ∀ y ∈ (↑D : Set 𝔸), π y = y := fun y hy => hπD y (Finset.mem_coe.1 hy)
        have hQfπ : π • Qf = Qf := smul_eq_of_fixes_supp fun y hy => hπD y (hQf hy)
        have hsub : D ⊆ insert a D := Finset.subset_insert a D
        obtain ⟨h1, h2⟩ := h b hb
        refine ⟨⟨∅, sem Qf, s.map π.toEmbedding, fun _ _ hy => hy.1.elim, fun _ _ hy => hy.1,
          supports_set fun _ _ _ h' => h'.elim, ?_,
          Tree.proof_supports_sub_of_supports hc hsub (fun _ _ => rfl), (hl hj).trans (hp.trans hsub),
          ?_⟩, fun pp' hpp' => ⟨Q₀, S₀, s.map π.toEmbedding, hQ', hS', supports_mono hsub hQ,
          supports_mono hsub hS, Tree.proof_supports_sub_of_supports hc hsub (fun σ hσ =>
            congrArg Sum.inl (hσ a (Finset.mem_coe.2 (Finset.mem_insert_self a D)))),
          hz hpp' ((hr hj).trans (hp.trans hsub)) (by
            rw [supp_hdl]
            exact Finset.insert_subset_insert a hQf), ?_⟩⟩
        · refine supports_set fun σ hσ y hy => ?_
          have := hsem σ Qf y hy
          rwa [smul_eq_of_fixes_supp fun z hz =>
            hσ z (Finset.mem_coe.2 (Finset.mem_insert_of_mem (hQf hz)))] at this
        · exact (h1.proof_smul hE hsem π (Q := fun _ => ∅) (Q' := fun _ => ∅) (Sp' := fun _ => sem Qf)
            (fun _ _ h' => h'.elim) (fun _ y hy => by
              have := hsem π Qf y hy
              rwa [hQfπ] at this)).proof_cast hins (Tree.proof_smul_sub_of_supports hc hπc _)
            (smul_eq_of_fixes_supp fun y hy => hπD y (hp (hl hj hy)))
        · have hjb : Join pp (hdl W b Qf) (π • pp') := by
            have := NomSepAlg.join_smul π hpp'
            rwa [smul_eq_of_fixes_supp fun y hy => hπD y (hp (hr hj hy)), smul_hdl, hπa, hQfπ]
              at this
          have hpp2 : π • π • pp' = pp' := by
            have h3 := smul_inv_smul π pp'
            rwa [hinv] at h3
          exact ((h2 _ hjb).proof_smul hE hsem π (Q' := fun _ => Q₀) (Sp' := fun _ => S₀)
            (fun _ _ hy => hQ.smul_mem hπc hy) (fun _ _ hy => hS.smul_mem hπc hy)).proof_cast hins
            ((Tree.proof_smul_sub_of_supports hc hπc _).trans (congrArg κ (congrArg Sum.inl hπb))) hpp2
      join := fun a κ e => by
        subst e
        obtain ⟨Qf, p₀, hj, h⟩ := hF.join a κ rfl
        exact ⟨Qf, p₀, hj, fun pq hpq p' hp' => ⟨Q₀, S₀, s, hQ', hS',
          supports_mono Finset.subset_union_left hQ, supports_mono Finset.subset_union_left hS,
          Tree.proof_supports_sub_of_supports hc Finset.subset_union_left (fun _ _ => rfl),
          hz hp' ((hl hj).trans (hp.trans Finset.subset_union_left)) Finset.subset_union_right,
          (h pq hpq p' hp').proof_cast (Finset.union_right_comm D s (supp pq)) rfl rfl⟩⟩
      detach := fun a κ e => by
        subst e
        obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach a κ rfl
        exact ⟨Qf, p₀, hj, he, Q₀, S₀, s, hQ', hS', hQ, hS,
          Tree.proof_supports_sub_of_supports hc subset_rfl (fun _ _ => rfl), (hl hj).trans hp, h⟩
      newlock := fun Rf κ e => by
        subst e
        obtain ⟨hP, pR, p₀, hm, hj, h⟩ := hF.newlock Rf κ rfl
        have hRf : supp (𝔸 := 𝔸) (Rf : Fml) ⊆ D :=
          supp_subset (supports_arg (Tree.supports_node_act hc))
        refine ⟨hP, pR, p₀, hm, hj, fun ℓ hℓ p' hp' => ?_⟩
        obtain ⟨b, π, hb, hπD, hπa, hπb, hinv, hins⟩ := hswap ℓ hℓ
        have hπc : ∀ y ∈ (↑D : Set 𝔸), π y = y := fun y hy => hπD y (Finset.mem_coe.1 hy)
        have hsub : D ⊆ insert ℓ D := Finset.subset_insert ℓ D
        have hjb : Join p₀ (cell W b (LCell.full false Rf)) (π • p') := by
          have := NomSepAlg.join_smul π hp'
          rw [smul_eq_of_fixes_supp fun y hy => hπD y (hp (hr hj hy)), smul_cell, hπa] at this
          have e3 : π • LCell.full false Rf = LCell.full false Rf :=
            LCell.ext rfl rfl (smul_eq_of_fixes_supp fun y hy => hπD y (hRf hy))
          rwa [e3] at this
        have hpp2 : π • π • p' = p' := by
          have h3 := smul_inv_smul π p'
          rwa [hinv] at h3
        exact ⟨Q₀, S₀, s.map π.toEmbedding, hQ', hS', supports_mono hsub hQ,
          supports_mono hsub hS, Tree.proof_supports_sub_of_supports hc hsub (fun σ hσ =>
            hσ ℓ (Finset.mem_coe.2 (Finset.mem_insert_self ℓ D))),
          hz hp' ((hr hj).trans (hp.trans hsub)) (by
            rw [supp_cell]
            exact Finset.insert_subset_insert ℓ hRf),
          ((h b hb _ hjb).proof_smul hE hsem π (Q' := fun _ => Q₀) (Sp' := fun _ => S₀)
            (fun _ _ hy => hQ.smul_mem hπc hy) (fun _ _ hy => hS.smul_mem hπc hy)).proof_cast hins
            ((Tree.proof_smul_sub_of_supports hc hπc _).trans (congrArg κ hπb)) hpp2⟩
      acquire := fun ℓ κ e => by
        subst e
        obtain ⟨cl, p₀, hh, hj, h⟩ := hF.acquire ℓ κ rfl
        have hcl : supp (cell W ℓ cl) ⊆ D := (hr hj).trans hp
        refine ⟨cl, p₀, hh, hj, fun pR hpR p₁ p' h1 h2 => ⟨Q₀, S₀, s, hQ', hS',
          supports_mono Finset.subset_union_left hQ, supports_mono Finset.subset_union_left hS,
          Tree.proof_supports_sub_of_supports hc Finset.subset_union_left (fun _ _ => rfl), ?_,
          (h pR hpR p₁ p' h1 h2).proof_cast (Finset.union_right_comm D s (supp pR)) rfl rfl⟩⟩
        refine hz h2 (hz h1 ((hl hj).trans (hp.trans Finset.subset_union_left)) ?_)
          Finset.subset_union_right
        rw [supp_cell] at hcl ⊢
        exact hcl.trans Finset.subset_union_left
      release := fun ℓ κ e => by
        subst e
        obtain ⟨cl, p₀, pR, p₁, hh, hj, hm, hj', h⟩ := hF.release ℓ κ rfl
        have hcl : supp (cell W ℓ cl) ⊆ D := (hr hj).trans hp
        refine ⟨cl, p₀, pR, p₁, hh, hj, hm, hj', fun p' hp' => ⟨Q₀, S₀, s, hQ', hS', hQ, hS,
          Tree.proof_supports_sub_of_supports hc subset_rfl (fun _ _ => rfl), ?_, h p' hp'⟩⟩
        refine hz hp' ((hr hj').trans ((hl hj).trans hp)) ?_
        rw [supp_cell] at hcl ⊢
        exact hcl
      destroy := fun ℓ κ e => by
        subst e
        obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy ℓ κ rfl
        exact ⟨Rf, p₀, hj, fun pR hpR p' hp' => ⟨Q₀, S₀, s, hQ', hS',
          supports_mono Finset.subset_union_left hQ, supports_mono Finset.subset_union_left hS,
          Tree.proof_supports_sub_of_supports hc Finset.subset_union_left (fun _ _ => rfl),
          hz hp' ((hl hj).trans (hp.trans Finset.subset_union_left)) Finset.subset_union_right,
          (h pR hpR p' hp').proof_cast (Finset.union_right_comm D s (supp pR)) rfl rfl⟩⟩ }

end Machine

end SSA
