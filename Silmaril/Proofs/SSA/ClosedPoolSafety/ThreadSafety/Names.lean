module

public import Silmaril.SSA.Krishnaswami.Thread.SafeDTotNames.Thms

/-!
# K3 for safety before a formula has been chosen

The proofs by cases on thread nodes adapt Neel Krishnaswami's
`lean/SSA/Thread/SafeDTotNames.lean` in *ssa-v2*. The new one-step
arguments work for both fixed points. The class of formula witnesses
for fork and newlock is explicit when names are forgotten.
-/

public section

universe u

namespace SSA.ClosedPoolSafety.Proofs

open Nom SepAlg Machine
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {tot : Prop} {Fml : Type u} [Nominal 𝔸 Fml]
  {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ} {X : Type u} [Nominal 𝔸 X]

variable {Q Q' : PostT 𝔸 W Fml X} {Sp Sp' : PostP 𝔸 W Fml} {D D' : Finset 𝔸}
  {c c' : Tree (thrSig 𝔸 S).R X} {p p' : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}

variable {R : SafeRel 𝔸 S W Fml X}

/-- Map the entire judgement, allowing an enlarged postcondition. -/
private def Transport (R : SafeRel 𝔸 S W Fml X) (π : FinPerm 𝔸) : SafeRel 𝔸 S W Fml X :=
  fun Q Sp D c p m O => ∀ Q' Sp' D' c' p',
    (∀ O D₁ y, y ∈ Q O D₁ → π • y ∈ Q' O (D₁.map π.toEmbedding)) →
    (∀ O D₁ y, y ∈ Sp O D₁ → π • y ∈ Sp' O (D₁.map π.toEmbedding)) →
    D = D'.map π⁻¹.toEmbedding → c = π⁻¹ • c' → p = π⁻¹ • p' → R Q' Sp' D' c' p' m O

private def Stable (R : SafeRel 𝔸 S W Fml X) : Prop :=
  ∀ π Q Sp D c p m O, R Q Sp D c p m O → Transport R π Q Sp D c p m O

private theorem transportStep (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hlvl : ∀ (π : FinPerm 𝔸) (φ : Fml), lvl (π • φ) = lvl φ)
    (π : FinPerm 𝔸) (hF : M.SafeTF tot sem lvl (Transport R π) Q Sp D c p m O) :
    Transport (M.SafeTF tot sem lvl R) π Q Sp D c p m O := by
  rintro Q' Sp' D' c' p' hQ hSp rfl rfl rfl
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
      bot := fun e => hF.bot (by
        rw [e]
        exact Tree.smul_bot π⁻¹)
      ret := fun x e => by
        have e' : π⁻¹ • c' = Tree.ret (π⁻¹ • x) := by rw [e, Tree.smul_ret]
        have := hQ _ _ _ (hF.ret _ e')
        rw [FinPerm.map_inv_map] at this
        have e2 : π • ((π⁻¹ • x, π⁻¹ • p') : X × Part 𝔸 W Fml) = (x, p') := by
          show (π • π⁻¹ • x, π • π⁻¹ • p') = _
          rw [smul_inv_smul, smul_inv_smul]
        rwa [e2] at this
      stop := fun κ e => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSig 𝔸 S).Act)
            fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.smul_inv_node_mk π _ _ κ
        have := hSp _ _ _ (hF.stop _ e')
        rwa [FinPerm.map_inv_map, smul_inv_smul] at this
      base := fun k v κ e g w hj => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inl k, π⁻¹ • v⟩ : (thrSig 𝔸 S).Act)
            fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.smul_inv_node_mk π _ _ κ
        have hj' : Join (π⁻¹ • p').1 (π⁻¹ • g) (π⁻¹ • w) := NomSepAlg.join_smul π⁻¹ hj
        obtain ⟨hnf, hne, hst⟩ := hF.base k (π⁻¹ • v) _ e' _ _ hj'
        refine ⟨?_, fun ht => ?_, fun B b w' hstep hd => ?_⟩
        · have := step_smul_ne_none hE π hnf
          rwa [smul_inv_smul, smul_inv_smul] at this
        · have := step_smul_ne_empty hE π (hne ht)
          rwa [smul_inv_smul, smul_inv_smul] at this
        · obtain ⟨h₀, hj₀, hr⟩ := hst _ _ _ (hstep.smul hE π⁻¹) ((Finset.disjoint_map _).2 hd)
          refine ⟨π • h₀, ?_, hr Q' Sp' _ _ _ hQ hSp ?_ ?_ ?_⟩
          · have := NomSepAlg.join_smul π hj₀
            rwa [smul_inv_smul, smul_inv_smul] at this
          · rw [Finset.map_union, Finset.map_union, map_supp, map_supp]
            rfl
          · show π⁻¹ • κ (π • π⁻¹ • b) = _
            rw [smul_inv_smul]
          · show _ = (π⁻¹ • π • h₀, π⁻¹ • p'.2)
            rw [inv_smul_smul]
            rfl
      fork := fun κ e => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inr .fork, PUnit.unit⟩ :
            (thrSig 𝔸 S).Act) fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.smul_inv_node_mk π _ _ κ
        obtain ⟨Qf, pc, pp, hQf, hj, hn, h⟩ := hF.fork _ e'
        refine ⟨π • Qf, π • pc, π • pp, ?_, hjf hj, fun ht => (hn ht).smul π,
          fun a ha => ⟨?_, fun pp'' hpp => ?_⟩⟩
        · rw [← map_supp, ← FinPerm.map_inv_map π D']
          exact Finset.map_subset_map.2 hQf
        · have h1 := (h _ (hmem a ha)).1
          rw [hlvl]
          exact h1 _ _ _ _ _ (fun _ _ _ h' => False.elim h')
            (fun _ _ y hy => ⟨hsem π Qf y hy.1, hy.2⟩) (hins a) rfl (inv_smul_smul π pc).symm
        · have hpp' : Join pp (hdl W (π⁻¹ a) Qf) (π⁻¹ • pp'') := by
            have := hjb hpp
            rwa [smul_hdl, inv_smul_smul] at this
          refine (h _ (hmem a ha)).2 _ hpp' Q' Sp' _ _ _ hQ hSp (hins a) ?_ rfl
          show π⁻¹ • κ (Sum.inl (π (π⁻¹ a))) = π⁻¹ • κ (Sum.inl a)
          rw [FinPerm.apply_inv_self]
      join := fun a κ e => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inr .join, π⁻¹ a⟩ : (thrSig 𝔸 S).Act)
            fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.smul_inv_node_mk π _ _ κ
        obtain ⟨Qf, p₀, hj, hb, h⟩ := hF.join _ _ e'
        refine ⟨π • Qf, π • p₀, ?_, fun ht => ?_, fun pq hpq p'' hp'' => ?_⟩
        · have := hjf hj
          rwa [smul_hdl, FinPerm.apply_inv_self] at this
        · rw [hlvl]
          exact hb ht
        · exact (h _ (hsemi _ _ hpq) _ (hjb hp'')) Q' Sp' _ _ _ hQ hSp (hun pq) rfl rfl
      detach := fun a κ e => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inr .detach, π⁻¹ a⟩ : (thrSig 𝔸 S).Act)
            fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.smul_inv_node_mk π _ _ κ
        obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach _ _ e'
        refine ⟨π • Qf, π • p₀, ?_, fun pq hpq => ?_,
          h Q' Sp' _ _ _ hQ hSp rfl rfl (inv_smul_smul π p₀).symm⟩
        · have := hjf hj
          rwa [smul_hdl, FinPerm.apply_inv_self] at this
        · have := he _ (hsemi _ _ hpq)
          rw [inv_smul_eq_iff] at this
          rw [this]
          exact NomSepAlg.smul_emp π
      newlock := fun κ e => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inr .newlock, PUnit.unit⟩ : (thrSig 𝔸 S).Act)
            fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.smul_inv_node_mk π _ _ κ
        obtain ⟨Rf, pR, p₀, hRf, hm, hj, hn, h⟩ := hF.newlock _ e'
        refine ⟨π • Rf, π • pR, π • p₀, ?_, hsem π _ _ hm, hjf hj, fun ht => (hn ht).smul π,
          fun ℓ hl p'' hp'' => ?_⟩
        · rw [← map_supp, ← FinPerm.map_inv_map π D']
          exact Finset.map_subset_map.2 hRf
        · have hp₁ : Join p₀ (cell W (π⁻¹ ℓ) (LCell.full false Rf)) (π⁻¹ • p'') := by
            have := hjb hp''
            rw [smul_cell] at this
            have he : π⁻¹ • LCell.full false (π • Rf) = LCell.full false Rf :=
              LCell.ext rfl rfl (inv_smul_smul π Rf)
            rwa [he] at this
          refine h _ (hmem ℓ hl) _ hp₁ Q' Sp' _ _ _ hQ hSp (hins ℓ) ?_ rfl
          show π⁻¹ • κ (π (π⁻¹ ℓ)) = π⁻¹ • κ ℓ
          rw [FinPerm.apply_inv_self]
      acquire := fun ℓ κ e => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inr .acquire, π⁻¹ ℓ⟩ : (thrSig 𝔸 S).Act)
            fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.smul_inv_node_mk π _ _ κ
        obtain ⟨cl, p₀, hh, hj, hb, h⟩ := hF.acquire _ _ e'
        have e5 : lvl (π • cl).fml = lvl cl.fml := hlvl π cl.fml
        refine ⟨π • cl, π • p₀, hh, ?_, fun ht => ?_, fun pR hpR p₁ p'' h1 h2 => ?_⟩
        · have := hjf hj
          rwa [smul_cell, FinPerm.apply_inv_self] at this
        · rw [e5]
          exact hb ht
        · have h1' : Join p₀ (cell W (π⁻¹ ℓ) (cl.setHeld true)) (π⁻¹ • p₁) := by
            have := hjb h1
            rw [smul_cell] at this
            have e3 : π⁻¹ • (π • cl).setHeld true = cl.setHeld true :=
              LCell.ext rfl rfl (inv_smul_smul π cl.fml)
            rwa [e3] at this
          have h2' : Join (π⁻¹ • p₁) (π⁻¹ • pR) (π⁻¹ • p'') := NomSepAlg.join_smul π⁻¹ h2
          rw [e5]
          exact (h _ (hsemi _ _ hpR) _ _ h1' h2') Q' Sp' _ _ _ hQ hSp (hun pR) rfl rfl
      release := fun ℓ κ e => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inr .release, π⁻¹ ℓ⟩ : (thrSig 𝔸 S).Act)
            fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.smul_inv_node_mk π _ _ κ
        obtain ⟨cl, p₀, pR, p₁, hh, hj, hm, hj', hn, h⟩ := hF.release _ _ e'
        have e5 : lvl (π • cl).fml = lvl cl.fml := hlvl π cl.fml
        refine ⟨π • cl, π • p₀, π • pR, π • p₁, hh, ?_, hsem π _ _ hm,
          NomSepAlg.join_smul π hj', fun ht => (hn ht).smul π, fun p'' hp'' => ?_⟩
        · have := hjf hj
          rwa [smul_cell, FinPerm.apply_inv_self] at this
        · have hp₁ : Join p₁ (cell W (π⁻¹ ℓ) (cl.setHeld false)) (π⁻¹ • p'') := by
            have := hjb hp''
            rw [smul_cell] at this
            have e3 : π⁻¹ • (π • cl).setHeld false = cl.setHeld false :=
              LCell.ext rfl rfl (inv_smul_smul π cl.fml)
            rwa [e3] at this
          rw [e5]
          exact (h _ hp₁) Q' Sp' _ _ _ hQ hSp rfl rfl rfl
      destroy := fun ℓ κ e => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inr .destroy, π⁻¹ ℓ⟩ : (thrSig 𝔸 S).Act)
            fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.smul_inv_node_mk π _ _ κ
        obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy _ _ e'
        refine ⟨π • Rf, π • p₀, ?_, fun pR hpR p'' hp'' => ?_⟩
        · have := hjf hj
          rwa [smul_cell, FinPerm.apply_inv_self] at this
        · exact (h _ (hsemi _ _ hpR) _ (hjb hp'')) Q' Sp' _ _ _ hQ hSp (hun pR) rfl rfl }

/-- Close a coinduction witness under permutations and postcondition weakening. -/
private inductive Orbit (R : SafeRel 𝔸 S W Fml X) : SafeRel 𝔸 S W Fml X
  | of {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml}
    {D : Finset 𝔸} {c : Tree (thrSig 𝔸 S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ} : R Q Sp D c p m O → Orbit R Q Sp D c p m O
  | rename (π : FinPerm 𝔸) {Q Q' : PostT 𝔸 W Fml X} {Sp Sp' : PostP 𝔸 W Fml}
    {D : Finset 𝔸} {c : Tree (thrSig 𝔸 S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hq : ∀ O D₁ y, y ∈ Q O D₁ → π • y ∈ Q' O (D₁.map π.toEmbedding))
    (hs : ∀ O D₁ y, y ∈ Sp O D₁ → π • y ∈ Sp' O (D₁.map π.toEmbedding)) :
    Orbit R Q Sp (D.map π⁻¹.toEmbedding) (π⁻¹ • c) (π⁻¹ • p) m O → Orbit R Q' Sp' D c p m O

omit [Infinite 𝔸] in
private theorem orbitStable : Stable (Orbit R) := by
  rintro π Q Sp D c p m O h Q' Sp' D' c' p' hQ hSp rfl rfl rfl
  exact .rename π hQ hSp h

omit [Infinite 𝔸] in
private theorem stable_apply (hR : Stable R) (π : FinPerm 𝔸)
    (hQ : ∀ O D₁ y, y ∈ Q O D₁ → π • y ∈ Q' O (D₁.map π.toEmbedding))
    (hSp : ∀ O D₁ y, y ∈ Sp O D₁ → π • y ∈ Sp' O (D₁.map π.toEmbedding))
    (hs : R Q Sp D c p m O) : R Q' Sp' (D.map π.toEmbedding) (π • c) (π • p) m O :=
  hR π _ _ _ _ _ _ _ hs _ _ _ _ _ hQ hSp
    (FinPerm.map_map_inv π D).symm (inv_smul_smul π c).symm (inv_smul_smul π p).symm

variable (hE : M.Equivariant)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
  (hlvl : ∀ (π : FinPerm 𝔸) (φ : Fml), lvl (π • φ) = lvl φ)

include hE hsem hlvl

private theorem orbitSafe
    (h : ∀ Q Sp D c p m O, R Q Sp D c p m O → M.SafeTF tot sem lvl (Orbit R) Q Sp D c p m O)
    (hs : Orbit R Q Sp D c p m O) : M.SafeT tot sem lvl Q Sp D c p m O := by
  refine ⟨Orbit R, hs, ?_⟩
  intro Q Sp D c p m O hr
  induction hr with
  | of hs => exact h _ _ _ _ _ _ _ hs
  | rename π hQ hSp _ ih =>
    exact transportStep hE hsem hlvl π (ih.mono (orbitStable π))
      _ _ _ _ _ hQ hSp rfl rfl rfl

private theorem totalStable : Stable (M.SafeTot (X := X) tot sem lvl) := by
  intro π Q Sp D c p m O hs
  refine SafeTot.induction (P := Transport (M.SafeTot tot sem lvl) π) ?_ hs
  intro Q Sp D c p m O hF Q' Sp' D' c' p' hQ hSp hD hc hp
  exact SafeTot.fold (transportStep hE hsem hlvl π (hF.mono fun _ _ _ _ _ _ _ h => h.2)
    _ _ _ _ _ hQ hSp hD hc hp)

theorem partial_smul (π : FinPerm 𝔸)
    (hQ : ∀ O D₁ y, y ∈ Q O D₁ → π • y ∈ Q' O (D₁.map π.toEmbedding))
    (hSp : ∀ O D₁ y, y ∈ Sp O D₁ → π • y ∈ Sp' O (D₁.map π.toEmbedding))
    (hs : M.SafeT tot sem lvl Q Sp D c p m O) :
    M.SafeT tot sem lvl Q' Sp' (D.map π.toEmbedding) (π • c) (π • p) m O :=
  orbitSafe (R := M.SafeT tot sem lvl) hE hsem hlvl
    (fun _ _ _ _ _ _ _ h => h.unfold.mono fun _ _ _ _ _ _ _ hr => .of hr)
    (stable_apply orbitStable π hQ hSp (Orbit.of hs))

theorem total_smul (π : FinPerm 𝔸)
    (hQ : ∀ O D₁ y, y ∈ Q O D₁ → π • y ∈ Q' O (D₁.map π.toEmbedding))
    (hSp : ∀ O D₁ y, y ∈ Sp O D₁ → π • y ∈ Sp' O (D₁.map π.toEmbedding))
    (hs : M.SafeTot tot sem lvl Q Sp D c p m O) :
    M.SafeTot tot sem lvl Q' Sp' (D.map π.toEmbedding) (π • c) (π • p) m O :=
  stable_apply (totalStable hE hsem hlvl) π hQ hSp hs


omit hE hsem hlvl

private def ForgetInto (R : SafeRel 𝔸 S W Fml X) : SafeRel 𝔸 S W Fml X :=
  fun Q Sp E c p m O =>
    ∀ (Q₀ : Finset ℕ → Set (X × Part 𝔸 W Fml)) (S₀ : Finset ℕ → Set (Part 𝔸 W Fml))
      (D s : Finset 𝔸) (Q' : PostT 𝔸 W Fml X) (Sp' : PostP 𝔸 W Fml),
      (∀ φ : Fml, supp φ ∩ s ⊆ D) →
      Q = (fun O _ => Q₀ O) → Sp = (fun O _ => S₀ O) → E = D ∪ s →
      (∀ O D', namesPostT Q₀ O D' ⊆ Q' O D') → (∀ O D', namesStopT S₀ O D' ⊆ Sp' O D') →
      (∀ O, Supports (↑D : Set 𝔸) (Q₀ O)) → (∀ O, Supports (↑D : Set 𝔸) (S₀ O)) →
      Supports (↑D : Set 𝔸) c → supp p ⊆ D → R Q' Sp' D c p m O

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem castRel {R : SafeRel 𝔸 S W Fml X} (hs : R Q Sp D c p m O) (hD : D = D')
    (hc : c = c') (hp : p = p') : R Q Sp D' c' p' m O := by
  subst hD hc hp
  exact hs

include hE hsem in
private theorem forgetStep (hW1 : NomSepAlg.W1 𝔸 W) (hR : Stable R)
    (hF : M.SafeTF tot sem lvl (ForgetInto R) Q Sp D' c p m O) :
    ForgetInto (M.SafeTF tot sem lvl R) Q Sp D' c p m O := by
  rintro Q₀ S₀ D s Q' Sp' hf rfl rfl rfl hQ' hS' hQ hS hc hp
  have keep : ∀ {E : Finset 𝔸}, D ⊆ E → ∀ φ : Fml, supp φ ∩ s ⊆ E :=
    fun hd φ => (hf φ).trans hd
  have hidden : ∀ φ : Fml, supp φ ⊆ D ∪ s → supp φ ⊆ D := by
    intro φ hh a ha
    exact (Finset.mem_union.1 (hh ha)).elim id fun h => hf φ (Finset.mem_inter.2 ⟨ha, h⟩)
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
      π a = b ∧ π b = a ∧ π⁻¹ = π ∧ (insert b D).map π.toEmbedding = insert a D := fun a ha => by
    obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (D ∪ s)
    have hbD : b ∉ D := fun h' => hb (Finset.mem_union_left _ h')
    have hπD : ∀ x ∈ D, FinPerm.swap a b x = x := fun x hx =>
      FinPerm.swap_apply_of_ne_of_ne (fun h' => ha (h' ▸ hx)) (fun h' => hbD (h' ▸ hx))
    refine ⟨b, FinPerm.swap a b, hb, hπD, FinPerm.swap_apply_left a b,
      FinPerm.swap_apply_right a b, FinPerm.swap_inv a b, ?_⟩
    rw [Finset.map_insert, FinPerm.map_eq_of_fixes hπD]
    exact congrArg (fun z => insert z D) (FinPerm.swap_apply_right a b)
  -- the postconditions with the names of the part, after a permutation that fixes the names known
  have hnQ : ∀ σ : FinPerm 𝔸, (∀ a ∈ D, σ a = a) → ∀ (O : Finset ℕ) (D₁ : Finset 𝔸)
      (y : X × Part 𝔸 W Fml), y ∈ namesPostT Q₀ O D₁ → σ • y ∈ Q' O (D₁.map σ.toEmbedding) :=
    fun σ hσ O D₁ y hy => hQ' O _ ⟨(hQ O).smul_mem (fun a ha => hσ a (Finset.mem_coe.1 ha)) hy.1, by
      show supp (σ • y.2) ⊆ _
      rw [← map_supp]
      exact Finset.map_subset_map.2 hy.2⟩
  have hnS : ∀ σ : FinPerm 𝔸, (∀ a ∈ D, σ a = a) → ∀ (O : Finset ℕ) (D₁ : Finset 𝔸)
      (y : Part 𝔸 W Fml), y ∈ namesStopT S₀ O D₁ → σ • y ∈ Sp' O (D₁.map σ.toEmbedding) :=
    fun σ hσ O D₁ y hy => hS' O _ ⟨(hS O).smul_mem (fun a ha => hσ a (Finset.mem_coe.1 ha)) hy.1, by
      rw [← map_supp]
      exact Finset.map_subset_map.2 hy.2⟩
  have hmono : ∀ {D₁ : Finset 𝔸}, D ⊆ D₁ → (∀ O, Supports (↑D₁ : Set 𝔸) (Q₀ O)) ∧
      ∀ O, Supports (↑D₁ : Set 𝔸) (S₀ O) := fun h =>
    ⟨fun O => supports_mono h (hQ O), fun O => supports_mono h (hS O)⟩
  exact
    { sup := hc
      bot := hF.bot
      ret := fun x e => hQ' O D ⟨hF.ret x e, hp⟩
      stop := fun κ e => hS' O D ⟨hF.stop κ e, hp⟩
      base := fun k v κ e g w hj => by
        subst e
        obtain ⟨hnf, hne, hst⟩ := hF.base k v κ rfl g w hj
        refine ⟨hnf, hne, fun B b w' hstep hd => ?_⟩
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
          have := hstep.smul hE π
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
        have hsub : D ⊆ D ∪ supp w ∪ supp ((π • b, π • w') : S.Ret k × W) := fun a ha =>
          Finset.mem_union_left _ (Finset.mem_union_left _ ha)
        have eE : D ∪ s ∪ supp w ∪ supp ((π • b, π • w') : S.Ret k × W)
            = D ∪ supp w ∪ supp ((π • b, π • w') : S.Ret k × W) ∪ s := by
          ext x
          simp only [Finset.mem_union]
          tauto
        have hb : Supports (↑(D ∪ supp w ∪ supp ((π • b, π • w') : S.Ret k × W)) : Set 𝔸)
            (π • b) :=
          supports_mono (fun a ha => Finset.mem_union_right _ (by
            rw [supp_prod]
            exact Finset.mem_union_left _ ha)) (supp_supports (π • b))
        have hnames : supp ((h'', p.2) : Part 𝔸 W Fml)
            ⊆ D ∪ supp w ∪ supp ((π • b, π • w') : S.Ret k × W) := by
          rw [supp_prod]
          refine Finset.union_subset (fun a ha => Finset.mem_union_right _ ?_) fun a ha =>
            hsub (hp (by
              rw [show p = (p.1, p.2) from rfl, supp_prod]
              exact Finset.mem_union_right _ ha))
          rw [supp_prod, hW1 _ _ _ hj'']
          exact Finset.mem_union_right _ (Finset.mem_union_left _ ha)
        have h3 := hr'' Q₀ S₀ _ s (namesPostT Q₀) (namesStopT S₀) (keep hsub) rfl rfl eE
          (fun _ _ => subset_rfl) (fun _ _ => subset_rfl) (hmono hsub).1 (hmono hsub).2
          (Tree.supports_sub_of_supports hc hsub hb) hnames
        have hset : (D ∪ supp w ∪ supp ((π • b, π • w') : S.Ret k × W)).map π⁻¹.toEmbedding
            = D ∪ supp w ∪ supp ((b, w') : S.Ret k × W) := by
          have e1 : π⁻¹ • ((π • b, π • w') : S.Ret k × W) = (b, w') := by
            show (π⁻¹ • π • b, π⁻¹ • π • w') = _
            rw [inv_smul_smul, inv_smul_smul]
          rw [Finset.map_union, Finset.map_union, FinPerm.map_eq_of_fixes hiD,
            FinPerm.map_eq_of_fixes hiw, map_supp, e1]
        have hpart : π⁻¹ • ((h'', p.2) : Part 𝔸 W Fml) = (π⁻¹ • h'', p.2) :=
          Prod.ext rfl (show π⁻¹ • p.2 = p.2 from congrArg Prod.snd hpi)
        exact ⟨π⁻¹ • h'', hjn, castRel
          (stable_apply hR π⁻¹ (hnQ π⁻¹ hiD) (hnS π⁻¹ hiD) h3) hset
          ((Tree.smul_sub_of_supports hc hiD' _).trans (congrArg κ (inv_smul_smul π b))) hpart⟩
      fork := fun κ e => by
        subst e
        obtain ⟨Qf, pc, pp, hQf', hj, hn, h⟩ := hF.fork κ rfl
        have hQf := hidden Qf hQf'
        refine ⟨Qf, pc, pp, hQf, hj, hn, fun a ha => ?_⟩
        obtain ⟨b, π, hb, hπD, hπa, hπb, hinv, hins⟩ := hswap a ha
        have hπc : ∀ y ∈ (↑D : Set 𝔸), π y = y := fun y hy => hπD y (Finset.mem_coe.1 hy)
        have hQfπ : π • Qf = Qf := smul_eq_of_fixes_supp fun y hy => hπD y (hQf hy)
        have hsub : D ⊆ insert b D := Finset.subset_insert b D
        obtain ⟨h1, h2⟩ := h b hb
        refine ⟨?_, fun pp' hpp' => ?_⟩
        · have hSc : ∀ O : Finset ℕ, Supports (↑(insert b D) : Set 𝔸)
              {q : Part 𝔸 W Fml | q ∈ sem Qf ∧ (tot → O = ∅)} := fun O =>
            supports_set fun σ hσ y hy => ⟨by
              have := hsem σ Qf y hy.1
              rwa [smul_eq_of_fixes_supp fun z hz =>
                hσ z (Finset.mem_coe.2 (hsub (hQf hz)))] at this, hy.2⟩
          have h3 := h1 (fun _ => ∅) (fun O => {q | q ∈ sem Qf ∧ (tot → O = ∅)}) (insert b D) s
            (namesPostT fun _ => ∅) (namesStopT fun O => {q | q ∈ sem Qf ∧ (tot → O = ∅)})
            (keep hsub) rfl rfl (Finset.insert_union b D s).symm (fun _ _ => subset_rfl)
            (fun _ _ => subset_rfl) (fun _ => supports_set fun _ _ _ h' => h'.elim) hSc
            (Tree.supports_sub_of_supports hc hsub (fun _ _ => rfl))
            ((hl hj).trans (hp.trans hsub))
          exact castRel (stable_apply hR π (Q := namesPostT fun _ => ∅)
            (Sp := namesStopT fun O => {q | q ∈ sem Qf ∧ (tot → O = ∅)}) (Q' := fun _ _ => ∅)
            (Sp' := stopPost tot sem Qf) (fun _ _ _ hy => hy.1.elim) (fun _ _ y hy => ⟨by
              have := hsem π Qf y hy.1.1
              rwa [hQfπ] at this, hy.1.2⟩) h3) hins (Tree.smul_sub_of_supports hc hπc _)
            (smul_eq_of_fixes_supp fun y hy => hπD y (hp (hl hj hy)))
        · have hjb : Join pp (hdl W b Qf) (π • pp') := by
            have := NomSepAlg.join_smul π hpp'
            rwa [smul_eq_of_fixes_supp fun y hy => hπD y (hp (hr hj hy)), smul_hdl, hπa, hQfπ]
              at this
          have hpp2 : π • π • pp' = pp' := by
            have h3 := smul_inv_smul π pp'
            rwa [hinv] at h3
          have h4 := (h2 _ hjb) Q₀ S₀ (insert b D) s (namesPostT Q₀) (namesStopT S₀) (keep hsub) rfl rfl
            (Finset.insert_union b D s).symm (fun _ _ => subset_rfl) (fun _ _ => subset_rfl)
            (hmono hsub).1 (hmono hsub).2
            (Tree.supports_sub_of_supports hc hsub (fun σ hσ =>
              congrArg Sum.inl (hσ b (Finset.mem_coe.2 (Finset.mem_insert_self b D)))))
            (hz hjb ((hr hj).trans (hp.trans hsub)) (by
              rw [supp_hdl]
              exact Finset.insert_subset_insert b hQf))
          exact castRel (stable_apply hR π (hnQ π hπD) (hnS π hπD) h4) hins
            ((Tree.smul_sub_of_supports hc hπc _).trans (congrArg κ (congrArg Sum.inl hπb))) hpp2
      join := fun a κ e => by
        subst e
        obtain ⟨Qf, p₀, hj, hb, h⟩ := hF.join a κ rfl
        exact ⟨Qf, p₀, hj, hb, fun pq hpq p' hp' =>
          (h pq hpq p' hp') Q₀ S₀ (D ∪ supp pq) s Q' Sp' (keep Finset.subset_union_left) rfl rfl
            (Finset.union_right_comm D s (supp pq)) hQ' hS'
            (hmono Finset.subset_union_left).1 (hmono Finset.subset_union_left).2
            (Tree.supports_sub_of_supports hc Finset.subset_union_left (fun _ _ => rfl))
            (hz hp' ((hl hj).trans (hp.trans Finset.subset_union_left))
              Finset.subset_union_right)⟩
      detach := fun a κ e => by
        subst e
        obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach a κ rfl
        exact ⟨Qf, p₀, hj, he, h Q₀ S₀ D s Q' Sp' hf rfl rfl rfl hQ' hS' hQ hS
          (Tree.supports_sub_of_supports hc subset_rfl (fun _ _ => rfl)) ((hl hj).trans hp)⟩
      newlock := fun κ e => by
        subst e
        obtain ⟨Rf, pR, p₀, hRf', hm, hj, hn, h⟩ := hF.newlock κ rfl
        have hRf := hidden Rf hRf'
        refine ⟨Rf, pR, p₀, hRf, hm, hj, hn, fun ℓ hℓ p' hp' => ?_⟩
        obtain ⟨b, π, hb, hπD, hπa, hπb, hinv, hins⟩ := hswap ℓ hℓ
        have hπc : ∀ y ∈ (↑D : Set 𝔸), π y = y := fun y hy => hπD y (Finset.mem_coe.1 hy)
        have hsub : D ⊆ insert b D := Finset.subset_insert b D
        have hjb : Join p₀ (cell W b (LCell.full false Rf)) (π • p') := by
          have := NomSepAlg.join_smul π hp'
          rw [smul_eq_of_fixes_supp fun y hy => hπD y (hp (hr hj hy)), smul_cell, hπa] at this
          have e3 : π • LCell.full false Rf = LCell.full false Rf :=
            LCell.ext rfl rfl (smul_eq_of_fixes_supp fun y hy => hπD y (hRf hy))
          rwa [e3] at this
        have hpp2 : π • π • p' = p' := by
          have h3 := smul_inv_smul π p'
          rwa [hinv] at h3
        have h4 := (h b hb _ hjb) Q₀ S₀ (insert b D) s (namesPostT Q₀) (namesStopT S₀) (keep hsub) rfl rfl
          (Finset.insert_union b D s).symm (fun _ _ => subset_rfl) (fun _ _ => subset_rfl)
          (hmono hsub).1 (hmono hsub).2
          (Tree.supports_sub_of_supports hc hsub (fun σ hσ =>
            hσ b (Finset.mem_coe.2 (Finset.mem_insert_self b D))))
          (hz hjb ((hr hj).trans (hp.trans hsub)) (by
            rw [supp_cell]
            exact Finset.insert_subset_insert b hRf))
        exact castRel (stable_apply hR π (hnQ π hπD) (hnS π hπD) h4) hins
          ((Tree.smul_sub_of_supports hc hπc _).trans (congrArg κ hπb)) hpp2
      acquire := fun ℓ κ e => by
        subst e
        obtain ⟨cl, p₀, hh, hj, hb, h⟩ := hF.acquire ℓ κ rfl
        have hcl : supp (cell W ℓ cl) ⊆ D := (hr hj).trans hp
        refine ⟨cl, p₀, hh, hj, hb, fun pR hpR p₁ p' h1 h2 =>
          (h pR hpR p₁ p' h1 h2) Q₀ S₀ (D ∪ supp pR) s Q' Sp' (keep Finset.subset_union_left) rfl rfl
            (Finset.union_right_comm D s (supp pR)) hQ' hS'
            (hmono Finset.subset_union_left).1 (hmono Finset.subset_union_left).2
            (Tree.supports_sub_of_supports hc Finset.subset_union_left (fun _ _ => rfl)) ?_⟩
        refine hz h2 (hz h1 ((hl hj).trans (hp.trans Finset.subset_union_left)) ?_)
          Finset.subset_union_right
        rw [supp_cell] at hcl ⊢
        exact hcl.trans Finset.subset_union_left
      release := fun ℓ κ e => by
        subst e
        obtain ⟨cl, p₀, pR, p₁, hh, hj, hm, hj', hn, h⟩ := hF.release ℓ κ rfl
        have hcl : supp (cell W ℓ cl) ⊆ D := (hr hj).trans hp
        refine ⟨cl, p₀, pR, p₁, hh, hj, hm, hj', hn, fun p' hp' =>
          (h p' hp') Q₀ S₀ D s Q' Sp' hf rfl rfl rfl hQ' hS' hQ hS
            (Tree.supports_sub_of_supports hc subset_rfl (fun _ _ => rfl)) ?_⟩
        refine hz hp' ((hr hj').trans ((hl hj).trans hp)) ?_
        rw [supp_cell] at hcl ⊢
        exact hcl
      destroy := fun ℓ κ e => by
        subst e
        obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy ℓ κ rfl
        exact ⟨Rf, p₀, hj, fun pR hpR p' hp' =>
          (h pR hpR p' hp') Q₀ S₀ (D ∪ supp pR) s Q' Sp' (keep Finset.subset_union_left) rfl rfl
            (Finset.union_right_comm D s (supp pR)) hQ' hS'
            (hmono Finset.subset_union_left).1 (hmono Finset.subset_union_left).2
            (Tree.supports_sub_of_supports hc Finset.subset_union_left (fun _ _ => rfl))
            (hz hp' ((hl hj).trans (hp.trans Finset.subset_union_left))
              Finset.subset_union_right)⟩ }


/-- A witness before dropping knowledge, with the same tree and part. -/
private def Forgotten (R : SafeRel 𝔸 S W Fml X) : SafeRel 𝔸 S W Fml X :=
  fun Q Sp D c p m O => ∃ Q₀ S₀ s, (∀ φ : Fml, supp φ ∩ s ⊆ D) ∧
    (∀ O D', namesPostT Q₀ O D' ⊆ Q O D') ∧ (∀ O D', namesStopT S₀ O D' ⊆ Sp O D') ∧
    (∀ O, Supports (↑D : Set 𝔸) (Q₀ O)) ∧ (∀ O, Supports (↑D : Set 𝔸) (S₀ O)) ∧
    Supports (↑D : Set 𝔸) c ∧ supp p ⊆ D ∧
    R (fun O _ => Q₀ O) (fun O _ => S₀ O) (D ∪ s) c p m O

private theorem intoOrbit (hs : R Q Sp D c p m O) :
    ForgetInto (Orbit (Forgotten R)) Q Sp D c p m O := by
  rintro Q₀ S₀ D₀ s Q' Sp' hf rfl rfl rfl hQ' hS' hQ hS hc hp
  exact .of ⟨Q₀, S₀, s, hf, hQ', hS', hQ, hS, hc, hp, hs⟩

include hE hsem hlvl

theorem partial_forget_names (hW : NomSepAlg.W1 𝔸 W)
    {Q₀ : Finset ℕ → Set (X × Part 𝔸 W Fml)} {S₀ : Finset ℕ → Set (Part 𝔸 W Fml)}
    {s : Finset 𝔸} (hf : ∀ φ : Fml, supp φ ∩ s ⊆ D)
    (hQ : ∀ O, Supports (↑D : Set 𝔸) (Q₀ O)) (hS : ∀ O, Supports (↑D : Set 𝔸) (S₀ O))
    (hc : Supports (↑D : Set 𝔸) c) (hp : supp p ⊆ D)
    (hs : M.SafeT tot sem lvl (fun O _ => Q₀ O) (fun O _ => S₀ O) (D ∪ s) c p m O) :
    M.SafeT tot sem lvl (namesPostT Q₀) (namesStopT S₀) D c p m O := by
  refine orbitSafe (R := Forgotten (M.SafeT tot sem lvl)) hE hsem hlvl ?_
    (intoOrbit hs Q₀ S₀ D s _ _ hf rfl rfl rfl (fun _ _ => subset_rfl)
      (fun _ _ => subset_rfl) hQ hS hc hp)
  rintro Q Sp D c p m O ⟨Q₀, S₀, s, hf, hQ', hS', hQ, hS, hc, hp, hs⟩
  exact forgetStep hE hsem hW orbitStable (hs.unfold.mono fun _ _ _ _ _ _ _ hr => intoOrbit hr)
    Q₀ S₀ D s Q Sp hf rfl rfl rfl hQ' hS' hQ hS hc hp

theorem total_forget_names (hW : NomSepAlg.W1 𝔸 W)
    {Q₀ : Finset ℕ → Set (X × Part 𝔸 W Fml)} {S₀ : Finset ℕ → Set (Part 𝔸 W Fml)}
    {s : Finset 𝔸} (hf : ∀ φ : Fml, supp φ ∩ s ⊆ D)
    (hQ : ∀ O, Supports (↑D : Set 𝔸) (Q₀ O)) (hS : ∀ O, Supports (↑D : Set 𝔸) (S₀ O))
    (hc : Supports (↑D : Set 𝔸) c) (hp : supp p ⊆ D)
    (hs : M.SafeTot tot sem lvl (fun O _ => Q₀ O) (fun O _ => S₀ O) (D ∪ s) c p m O) :
    M.SafeTot tot sem lvl (namesPostT Q₀) (namesStopT S₀) D c p m O := by
  refine SafeTot.induction (P := ForgetInto (M.SafeTot tot sem lvl)) ?_ hs
    Q₀ S₀ D s _ _ hf rfl rfl rfl (fun _ _ => subset_rfl) (fun _ _ => subset_rfl) hQ hS hc hp
  intro Q Sp E c p m O hF Q₀ S₀ D s Q' Sp' hf eQ eS eD hQ' hS' hQ hS hc hp
  exact SafeTot.fold (forgetStep hE hsem hW (totalStable hE hsem hlvl)
    (hF.mono fun _ _ _ _ _ _ _ h => h.2) Q₀ S₀ D s Q' Sp' hf eQ eS eD hQ' hS' hQ hS hc hp)

end SSA.ClosedPoolSafety.Proofs
