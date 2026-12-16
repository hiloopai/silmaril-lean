module

public import Silmaril.SSA.SafeTransfer.Defs

/-!
The case analysis adapts Neel Krishnaswami's `SafeDTot.smul` in
`lean/SSA/Thread/SafeDTotNames.lean`. Here the two allocating clauses
rename existential witnesses. A single unfolding works for both fixed points.
-/

public section

universe u

namespace SSA.Machine

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {tot : Prop} {Fml : Type u} [Nominal 𝔸 Fml]
  {sem : Fml → Set (Part 𝔸 W Fml)} {lvl lvl' : Fml → ℕ} {X : Type u} [Nominal 𝔸 X]

variable {Q Q' : PostT 𝔸 W Fml X} {Sp Sp' : PostP 𝔸 W Fml}
  {D : Finset 𝔸} {c : Tree (thrSig 𝔸 S).R X} {p : Part 𝔸 W Fml}
  {m : WithTop ℕ} {O : Finset ℕ}

private def moved (π : FinPerm 𝔸) (R : SafeRel 𝔸 S W Fml X) : SafeRel 𝔸 S W Fml X :=
  fun Q' Sp' D' c' p' m O => ∃ Q Sp, MovesPost π Q Q' ∧ MovesPost π Sp Sp' ∧
    R Q Sp (D'.map π⁻¹.toEmbedding) (π⁻¹ • c') (π⁻¹ • p') m O

omit [Infinite 𝔸] in
private theorem moved_intro (π : FinPerm 𝔸) {R : SafeRel 𝔸 S W Fml X}
    (hs : R Q Sp D c p m O) (hQ : MovesPost π Q Q') (hSp : MovesPost π Sp Sp') :
    moved π R Q' Sp' (D.map π.toEmbedding) (π • c) (π • p) m O := by
  refine ⟨Q, Sp, hQ, hSp, ?_⟩
  rwa [FinPerm.map_map_inv, inv_smul_smul, inv_smul_smul]

private theorem move_step
    (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (hlvl : ∀ φ, lvl' (π • φ) = lvl φ)
    {R : SafeRel 𝔸 S W Fml X} {D' : Finset 𝔸}
    {c' : Tree (thrSig 𝔸 S).R X} {p' : Part 𝔸 W Fml}
    (hs : moved π (M.SafeTF tot sem lvl R) Q' Sp' D' c' p' m O) :
    M.SafeTF tot sem lvl' (moved π R) Q' Sp' D' c' p' m O := by
  obtain ⟨Q, Sp, hQ, hSp, hF⟩ := hs
  have go : ∀ {Q Sp D c p m O Q' Sp' D' c' p'}, R Q Sp D c p m O →
      MovesPost π Q Q' → MovesPost π Sp Sp' → D = D'.map π⁻¹.toEmbedding →
      c = π⁻¹ • c' → p = π⁻¹ • p' → moved π R Q' Sp' D' c' p' m O := by
    rintro Q Sp D c p m O Q' Sp' D' c' p' hr hQ hSp rfl rfl rfl
    exact ⟨Q, Sp, hQ, hSp, hr⟩
  have hknown : ∀ {φ : Fml}, supp φ ⊆ D'.map π⁻¹.toEmbedding → supp (π • φ) ⊆ D' := by
    intro φ hφ
    rw [← map_supp, ← FinPerm.map_inv_map π D']
    exact Finset.map_subset_map.2 hφ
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
          refine ⟨π • h₀, ?_, go hr hQ hSp ?_ ?_ ?_⟩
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
        have e' : π⁻¹ • c' = Tree.node (⟨.inr .fork, PUnit.unit⟩ : (thrSig 𝔸 S).Act)
            fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.smul_inv_node_mk π _ _ κ
        obtain ⟨Qf, pc, pp, hQf, hj, hn, h⟩ := hF.fork _ e'
        refine ⟨π • Qf, π • pc, π • pp, hknown hQf, hjf hj, fun ht => (hn ht).smul π,
          fun a ha => ⟨?_, fun pp'' hpp => ?_⟩⟩
        · rw [hlvl]
          exact go (h _ (hmem a ha)).1 (fun _ _ _ hy => hy.elim)
            (fun _ _ y hy => ⟨hsem π _ y hy.1, hy.2⟩) (hins a) rfl (inv_smul_smul π pc).symm
        · have hpp' : Join pp (hdl W (π⁻¹ a) Qf) (π⁻¹ • pp'') := by
            have := hjb hpp
            rwa [smul_hdl, inv_smul_smul] at this
          refine go ((h _ (hmem a ha)).2 _ hpp') hQ hSp (hins a) ?_ rfl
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
        · exact go (h _ (hsemi _ _ hpq) _ (hjb hp'')) hQ hSp (hun pq) rfl rfl
      detach := fun a κ e => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inr .detach, π⁻¹ a⟩ : (thrSig 𝔸 S).Act)
            fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.smul_inv_node_mk π _ _ κ
        obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach _ _ e'
        refine ⟨π • Qf, π • p₀, ?_, fun pq hpq => ?_,
          go h hQ hSp rfl rfl (inv_smul_smul π p₀).symm⟩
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
        refine ⟨π • Rf, π • pR, π • p₀, hknown hRf, hsem π _ _ hm, hjf hj,
          fun ht => (hn ht).smul π, fun ℓ hl p'' hp'' => ?_⟩
        have hp₁ : Join p₀ (cell W (π⁻¹ ℓ) (LCell.full false Rf)) (π⁻¹ • p'') := by
          have := hjb hp''
          rw [smul_cell] at this
          have eq : π⁻¹ • LCell.full false (π • Rf) = LCell.full false Rf :=
            LCell.ext rfl rfl (inv_smul_smul π Rf)
          rwa [eq] at this
        refine go (h _ (hmem ℓ hl) _ hp₁) hQ hSp (hins ℓ) ?_ rfl
        show π⁻¹ • κ (π (π⁻¹ ℓ)) = π⁻¹ • κ ℓ
        rw [FinPerm.apply_inv_self]
      acquire := fun ℓ κ e => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inr .acquire, π⁻¹ ℓ⟩ : (thrSig 𝔸 S).Act)
            fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.smul_inv_node_mk π _ _ κ
        obtain ⟨cl, p₀, hh, hj, hb, h⟩ := hF.acquire _ _ e'
        have e5 : lvl' (π • cl).fml = lvl cl.fml := hlvl cl.fml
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
          exact go (h _ (hsemi _ _ hpR) _ _ h1' h2') hQ hSp (hun pR) rfl rfl
      release := fun ℓ κ e => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inr .release, π⁻¹ ℓ⟩ : (thrSig 𝔸 S).Act)
            fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.smul_inv_node_mk π _ _ κ
        obtain ⟨cl, p₀, pR, p₁, hh, hj, hm, hj', hn, h⟩ := hF.release _ _ e'
        have e5 : lvl' (π • cl).fml = lvl cl.fml := hlvl cl.fml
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
          exact go (h _ hp₁) hQ hSp rfl rfl rfl
      destroy := fun ℓ κ e => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inr .destroy, π⁻¹ ℓ⟩ : (thrSig 𝔸 S).Act)
            fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.smul_inv_node_mk π _ _ κ
        obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy _ _ e'
        refine ⟨π • Rf, π • p₀, ?_, fun pR hpR p'' hp'' => ?_⟩
        · have := hjf hj
          rwa [smul_cell, FinPerm.apply_inv_self] at this
        · exact go (h _ (hsemi _ _ hpR) _ (hjb hp'')) hQ hSp (hun pR) rfl rfl }

theorem SafeTransfer.smulT
    (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (hlvl : ∀ φ, lvl' (π • φ) = lvl φ)
    (hQ : MovesPost π Q Q') (hSp : MovesPost π Sp Sp')
    (hs : M.SafeT tot sem lvl Q Sp D c p m O) :
    M.SafeT tot sem lvl' Q' Sp' (D.map π.toEmbedding) (π • c) (π • p) m O := by
  refine ⟨moved π (M.SafeT tot sem lvl), moved_intro π hs hQ hSp, ?_⟩
  rintro _ _ _ _ _ _ _ ⟨Q, Sp, hQ, hSp, h⟩
  exact move_step hE hsem π hlvl ⟨Q, Sp, hQ, hSp, h.unfold⟩

theorem SafeTransfer.smulTO {α : Ordinal.{u}}
    (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (hlvl : ∀ φ, lvl' (π • φ) = lvl φ)
    (hQ : MovesPost π Q Q') (hSp : MovesPost π Sp Sp')
    (hs : M.SafeTO tot sem lvl α Q Sp D c p m O) :
    M.SafeTO tot sem lvl' α Q' Sp' (D.map π.toEmbedding) (π • c) (π • p) m O := by
  induction α using WellFoundedLT.induction generalizing Q Sp D c p m O Q' Sp' with
  | _ α ih =>
    obtain ⟨β, hβ, hF⟩ := safeTO_iff.1 hs
    have h := move_step hE hsem π hlvl (moved_intro π hF hQ hSp)
    refine safeTO_iff.2 ⟨β, hβ, h.mono ?_⟩
    rintro _ _ _ _ _ _ _ ⟨_, _, hQ, hSp, h⟩
    simpa only [FinPerm.map_inv_map, smul_inv_smul] using ih β hβ hQ hSp h

/-- Stability needed when moving a large known set away from the private names of a step. -/
@[expose] def SafeTransfer.Renames (R : SafeRel 𝔸 S W Fml X) : Prop :=
  ∀ {Q Q' Sp Sp' D c p m O} (π : FinPerm 𝔸), MovesPost π Q Q' → MovesPost π Sp Sp' →
    R Q Sp D c p m O → R Q' Sp' (D.map π.toEmbedding) (π • c) (π • p) m O

theorem SafeTransfer.renamesTF
    (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (hlvl : ∀ (π : FinPerm 𝔸) φ, lvl (π • φ) = lvl φ)
    {R : SafeRel 𝔸 S W Fml X} (hR : Renames R) : Renames (M.SafeTF tot sem lvl R) := by
  intro Q Q' Sp Sp' D c p m O π hQ hSp hF
  refine (move_step hE hsem π (hlvl π) (moved_intro π hF hQ hSp)).mono ?_
  rintro _ _ _ _ _ _ _ ⟨_, _, hQ, hSp, h⟩
  simpa only [FinPerm.map_inv_map, smul_inv_smul] using hR π hQ hSp h

omit [DecidableEq 𝔸] [Infinite 𝔸] in
private theorem moves_permute {Y : Type u} [MulAction (FinPerm 𝔸) Y]
    (π : FinPerm 𝔸) (Q : Finset ℕ → Finset 𝔸 → Set Y) :
    MovesPost π Q (permutePost π Q) ∧ MovesPost π⁻¹ (permutePost π Q) Q := by
  constructor
  · intro O D y hy
    rw [permutePost, FinPerm.map_map_inv]
    exact ⟨y, hy, rfl⟩
  · rintro O D _ ⟨y, hy, rfl⟩
    rwa [inv_smul_smul]

theorem SafeTransfer.iffT {lvl' : Fml → ℕ}
    (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (hlvl : ∀ φ, lvl' (π • φ) = lvl φ) :
    M.SafeT tot sem lvl' (permutePost π Q) (permutePost π Sp)
      (D.map π.toEmbedding) (π • c) (π • p) m O ↔ M.SafeT tot sem lvl Q Sp D c p m O := by
  obtain ⟨hQ, hQi⟩ := moves_permute π Q
  obtain ⟨hSp, hSi⟩ := moves_permute π Sp
  refine ⟨fun h => ?_, smulT hE hsem π hlvl hQ hSp⟩
  have hi : ∀ φ, lvl (π⁻¹ • φ) = lvl' φ := fun φ => by rw [← hlvl, smul_inv_smul]
  simpa only [FinPerm.map_map_inv, inv_smul_smul] using smulT hE hsem π⁻¹ hi hQi hSi h

theorem SafeTransfer.iffTO {α : Ordinal.{u}} {lvl' : Fml → ℕ}
    (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (hlvl : ∀ φ, lvl' (π • φ) = lvl φ) :
    M.SafeTO tot sem lvl' α (permutePost π Q) (permutePost π Sp)
      (D.map π.toEmbedding) (π • c) (π • p) m O ↔ M.SafeTO tot sem lvl α Q Sp D c p m O := by
  obtain ⟨hQ, hQi⟩ := moves_permute π Q
  obtain ⟨hSp, hSi⟩ := moves_permute π Sp
  refine ⟨fun h => ?_, smulTO hE hsem π hlvl hQ hSp⟩
  have hi : ∀ φ, lvl (π⁻¹ • φ) = lvl' φ := fun φ => by rw [← hlvl, smul_inv_smul]
  simpa only [FinPerm.map_map_inv, inv_smul_smul] using smulTO hE hsem π⁻¹ hi hQi hSi h

end SSA.Machine
