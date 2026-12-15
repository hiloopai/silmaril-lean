module

public import Silmaril.SSA.Krishnaswami.Thread.PsiDet.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PsiDet.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z Z' : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Z']

section Bridge

theorem SegEnd.proof_smul (hE : M.Equivariant) (π : FinPerm 𝔸) {D D' : Finset 𝔸} {c : Tree S.R Z}
    {z : Z} {h h' : W} (hx : M.SegEnd D c h D' z h') :
    M.SegEnd (D.map π.toEmbedding) (π • c) (π • h) (D'.map π.toEmbedding) (π • z) (π • h') := by
  induction hx with
  | ret D z h =>
    rw [Tree.smul_ret]
    exact SegEnd.ret _ _ _
  | @step D D' k v κ h g w w' h' h'' B b z hw ha hd hw' _ ih =>
    rw [Tree.smul_node_mk]
    refine SegEnd.step (NomSepAlg.join_smul π hw) (ha.smul hE π) ((Finset.disjoint_map _).2 hd)
      (NomSepAlg.join_smul π hw') ?_
    have e : D.map π.toEmbedding ∪ supp (π • w) ∪ supp (π • b, π • w') =
        (D ∪ supp w ∪ supp (b, w')).map π.toEmbedding := by
      rw [Finset.map_union, Finset.map_union, map_supp, map_supp]
      rfl
    rw [e]
    show M.SegEnd _ (π • κ (π⁻¹ • π • b)) _ _ _ _
    rw [inv_smul_smul]
    exact ih

theorem Exits.proof_segEnd_perm (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    {D F : Finset 𝔸} {c : Tree S.R Z} {h g w w' : W} {B : Finset 𝔸} {x : Z}
    (hs : Supports (↑D : Set 𝔸) c) (hnf : ¬ M.Faults c h) (hj : Join h g w)
    (hx : M.Exits c w B x w') (hDF : D ⊆ F) (hB : Disjoint B F) :
    ∃ (π : FinPerm 𝔸) (D' : Finset 𝔸) (z : Z) (h' : W), (∀ a ∈ F, π a = a) ∧
      M.SegEnd D c h D' z h' ∧ π • z = x ∧ Join (π • h') (π • g) w' := by
  obtain ⟨B₁, x₁, w₁, hav, heq⟩ := hx.avoiding hE F
  obtain ⟨D', h', hend, hj'⟩ := ExitsAv.segEnd hW hP hs hnf hj (hav.mono hDF)
  obtain ⟨π, hπ, hfix, -, -⟩ := Res.exists_perm_of_mk_eq heq.symm F hav.disjoint hB
  have e1 : π • x₁ = x := congrArg Prod.fst hπ
  have e2 : π • w₁ = w' := congrArg Prod.snd hπ
  refine ⟨π, D', x₁, h', hfix, hend, e1, ?_⟩
  have := NomSepAlg.join_smul π hj'
  rwa [e2] at this

theorem Exits.proof_of_segEnd (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    {D F : Finset 𝔸} {c : Tree S.R Z} {h g w w' : W} {B : Finset 𝔸} {x : Z}
    {Φ : Finset 𝔸 → Z → W → Prop}
    (hΦ : ∀ (π : FinPerm 𝔸) (D' : Finset 𝔸) (z : Z) (h' : W), (∀ a ∈ F, π a = a) → Φ D' z h' →
      Φ (D'.map π.toEmbedding) (π • z) (π • h'))
    (hs : Supports (↑D : Set 𝔸) c) (hnf : ¬ M.Faults c h) (hj : Join h g w)
    (hend : ∀ D' z h', M.SegEnd D c h D' z h' → Φ D' z h')
    (hx : M.Exits c w B x w') (hDF : D ∪ supp g ⊆ F) (hB : Disjoint B F) :
    ∃ D₁ h₁, D ⊆ D₁ ∧ Join h₁ g w' ∧ Φ D₁ x h₁ := by
  obtain ⟨π, D', z, h', hfix, hx', rfl, hj'⟩ :=
    hx.proof_segEnd_perm hE hW hP hs hnf hj (Finset.union_subset_left hDF) hB
  have hg : π • g = g := smul_eq_of_fixes_supp fun a ha =>
    hfix a (hDF (Finset.mem_union_right _ ha))
  rw [hg] at hj'
  refine ⟨D'.map π.toEmbedding, π • h', ?_, hj', hΦ π D' z h' hfix (hend D' z h' hx')⟩
  have hD : D.map π.toEmbedding = D :=
    FinPerm.map_eq_of_fixes fun a ha => hfix a (hDF (Finset.mem_union_left _ ha))
  rw [← hD]
  exact Finset.map_subset_map.2 hx'.subset

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_mem_loopInv {I : Finset 𝔸 → X → W → Prop} {D₀ D : Finset 𝔸} {x : X} {h : W}
    (hD : D₀ ⊆ D) (hI : I D x h) : (x, h) ∈ loopInv I D₀ :=
  ⟨1, D, x, h, fun _ _ => rfl, hD, hI, by rw [one_smul, one_smul]⟩

omit [Infinite 𝔸] in
theorem proof_loopInv_supports (I : Finset 𝔸 → X → W → Prop) (D₀ : Finset 𝔸) :
    Supports (↑D₀ : Set 𝔸) (loopInv I D₀) := by
  refine supports_set fun σ hσ p hp => ?_
  obtain ⟨π, D, x, h, hπ, hD, hI, rfl⟩ := hp
  refine ⟨σ * π, D, x, h, fun a ha => ?_, hD, hI, by rw [mul_smul, mul_smul]; rfl⟩
  show σ (π a) = a
  rw [hπ a ha]
  exact hσ a (Finset.mem_coe.2 ha)

omit [Infinite 𝔸] in
theorem proof_loopInv_supports_sumPost (I : Finset 𝔸 → X → W → Prop) (D₀ : Finset 𝔸) :
    Supports (↑D₀ : Set 𝔸) (sumPost (Set.univ : Set (Y × W)) (loopInv I D₀)) := by
  have hQ : Supports (↑(∅ : Finset 𝔸) : Set 𝔸) (Set.univ : Set (Y × W)) :=
    supports_set fun _ _ _ _ => trivial
  have : Supports (↑(∅ ∪ D₀ : Finset 𝔸) : Set 𝔸)
      (sumPost (Set.univ : Set (Y × W)) (loopInv I D₀)) :=
    supports_sumPost hQ (proof_loopInv_supports I D₀)
  rwa [Finset.empty_union] at this

theorem proof_loopInv_round (hE : M.Equivariant) {Ψ : M.SegPred} {f : X → Tree S.R (Y ⊕ X)}
    {I : Finset 𝔸 → X → W → Prop} {D₀ : Finset 𝔸}
    (hsmul : ∀ (π : FinPerm 𝔸) (D : Finset 𝔸) (c : Tree S.R (Y ⊕ X)) (h : W),
      Ψ (Y ⊕ X) D c h → Ψ (Y ⊕ X) (D.map π.toEmbedding) (π • c) (π • h))
    (hf : FunSupports (↑D₀ : Set 𝔸) f)
    (H : ∀ D x h, D₀ ⊆ D → I D x h → Supports (↑D : Set 𝔸) (f x) ∧ Ψ (Y ⊕ X) D (f x) h ∧
      ∀ D' x' h', M.SegEnd D (f x) h D' (Sum.inr x') h' → I D' x' h')
    {x : X} {h : W} (hm : (x, h) ∈ loopInv I D₀) :
    ∃ D, D₀ ⊆ D ∧ Supports (↑D : Set 𝔸) (f x) ∧ Ψ (Y ⊕ X) D (f x) h ∧
      ∀ D' x' h', M.SegEnd D (f x) h D' (Sum.inr x') h' → (x', h') ∈ loopInv I D₀ := by
  obtain ⟨π, D, x₀, h₀, hπ, hD, hI, e⟩ := hm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  obtain ⟨hs, hΨ, hcl⟩ := H D x₀ h₀ hD hI
  have ef : π • f x₀ = f (π • x₀) := hf π (fun a ha => hπ a (Finset.mem_coe.1 ha)) x₀
  have hD₀ : D₀.map π.toEmbedding = D₀ := FinPerm.map_eq_of_fixes hπ
  refine ⟨D.map π.toEmbedding, ?_, ?_, ?_, fun D' x' h' hx => ?_⟩
  · rw [← hD₀]
    exact Finset.map_subset_map.2 hD
  · rw [← ef]
    exact supports_map_smul π hs
  · rw [← ef]
    exact hsmul π D _ _ hΨ
  · have hx' := hx.proof_smul hE π⁻¹
    rw [FinPerm.map_map_inv, ← ef, inv_smul_smul, inv_smul_smul, Sum.smul_inr] at hx'
    refine ⟨π, D'.map π⁻¹.toEmbedding, π⁻¹ • x', π⁻¹ • h', hπ, hD.trans hx'.subset,
      hcl _ _ _ hx', ?_⟩
    rw [smul_inv_smul, smul_inv_smul]

theorem proof_loopInv_triple (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    {Ψ : M.SegPred} {f : X → Tree S.R (Y ⊕ X)} {I : Finset 𝔸 → X → W → Prop} {D₀ : Finset 𝔸}
    (hsafe : ∀ (D : Finset 𝔸) (c : Tree S.R (Y ⊕ X)) (h : W), Ψ (Y ⊕ X) D c h → ¬ M.Faults c h)
    (hframe : ∀ (D : Finset 𝔸) (c : Tree S.R (Y ⊕ X)) (h g w : W),
      Ψ (Y ⊕ X) D c h → Join h g w → Ψ (Y ⊕ X) D c w)
    (hsmul : ∀ (π : FinPerm 𝔸) (D : Finset 𝔸) (c : Tree S.R (Y ⊕ X)) (h : W),
      Ψ (Y ⊕ X) D c h → Ψ (Y ⊕ X) (D.map π.toEmbedding) (π • c) (π • h))
    (hf : FunSupports (↑D₀ : Set 𝔸) f)
    (H : ∀ D x h, D₀ ⊆ D → I D x h → Supports (↑D : Set 𝔸) (f x) ∧ Ψ (Y ⊕ X) D (f x) h ∧
      ∀ D' x' h', M.SegEnd D (f x) h D' (Sum.inr x') h' → I D' x' h')
    (x : X) :
    M.Triple (f x) {h | (x, h) ∈ loopInv I D₀}
      (sumPost (Set.univ : Set (Y × W)) (loopInv I D₀)) := by
  intro h hh g w hj
  obtain ⟨D, hD, hs, hΨ, hcl⟩ := proof_loopInv_round hE hsmul hf H hh
  have hQI := proof_loopInv_supports_sumPost (Y := Y) I D₀
  refine ⟨hsafe D _ w (hframe D _ h g w hΨ hj), fun B z w' hex => ?_⟩
  obtain ⟨B₁, z₁, w₁, hex₁, heq, hB₁⟩ := hex.exists_rep_disjoint hE (D ∪ supp g)
  obtain ⟨D₁, h₁, -, hj₁, hm₁⟩ := hex₁.proof_of_segEnd hE hW hP
    (Φ := fun _ z h' => (z, h') ∈ sumPost (Set.univ : Set (Y × W)) (loopInv I D₀))
    (fun π _ z h' hπ hm => Supports.smul_mem hQI
      (fun a ha => hπ a (Finset.mem_union_left _ (hD (Finset.mem_coe.1 ha)))) hm)
    hs (hsafe D _ h hΨ) hj
    (fun D' z h' hx => by
      cases z with
      | inl y => exact Set.mem_univ (y, h')
      | inr x' => exact hcl D' x' h' hx)
    subset_rfl hB₁
  exact ⟨B₁, z₁, h₁, w₁, heq, hB₁.mono_right Finset.subset_union_right,
    ⟨D₀, hQI, hB₁.mono_right (hD.trans Finset.subset_union_left)⟩, hj₁, hm₁⟩

end Bridge

theorem ExitsTo.proof_smul (hE : M.Equivariant) (π : FinPerm 𝔸) {c : Tree S.R Z} {w : W}
    {o : Res 𝔸 (Z × W)} (h : M.ExitsTo c w o) : M.ExitsTo (π • c) (π • w) (π • o) := by
  obtain ⟨B, x, w', hx, rfl⟩ := h
  exact ⟨_, _, _, hx.smul hE π, rfl⟩

theorem OneOut.proof_smul (hE : M.Equivariant) (π : FinPerm 𝔸) {c : Tree S.R Z} {w : W}
    (h : M.OneOut c w) : M.OneOut (π • c) (π • w) := by
  obtain ⟨hnf, h⟩ := h
  have hto : ∀ o, M.ExitsTo (π • c) (π • w) o → M.ExitsTo c w (π⁻¹ • o) := fun o ho => by
    have := ho.proof_smul hE π⁻¹
    rwa [inv_smul_smul, inv_smul_smul] at this
  refine ⟨fun hf => hnf ((faults_smul_iff hE π).1 hf), ?_⟩
  rcases h with ⟨hd, hno⟩ | ⟨o, ho, hnd, hu⟩
  · exact Or.inl ⟨hd.smul hE π, fun o ho => hno _ (hto o ho)⟩
  · refine Or.inr ⟨π • o, ho.proof_smul hE π, fun hd => hnd ((diverges_smul_iff hE π).1 hd),
      fun o' ho' => ?_⟩
    rw [← hu _ (hto o' ho'), smul_inv_smul]

theorem proof_psiDet_iff {D : Finset 𝔸} {c : Tree S.R Z} {h : W} :
    psiDet M Z D c h ↔ ∀ g w, Join h g w → M.OneOut c w :=
  ⟨fun hc g w hj => hc h rfl g w hj, fun hc h₀ hh g w hj => by
    obtain rfl : h₀ = h := hh
    exact hc g w hj⟩

theorem proof_psiDet_smul (hE : M.Equivariant) (π : FinPerm 𝔸) {D : Finset 𝔸} {c : Tree S.R Z}
    {h : W} (hc : psiDet M Z D c h) : psiDet M Z (D.map π.toEmbedding) (π • c) (π • h) := by
  rw [proof_psiDet_iff] at hc ⊢
  intro g w hj
  have hj' := NomSepAlg.join_smul π⁻¹ hj
  rw [inv_smul_smul] at hj'
  have := (hc _ _ hj').proof_smul hE π
  rwa [smul_inv_smul] at this

theorem proof_psiDet_safe {D : Finset 𝔸} {c : Tree S.R Z} {h : W} (hc : psiDet M Z D c h) :
    ¬ M.Faults c h :=
  (proof_psiDet_iff.1 hc _ _ (join_emp h)).1

theorem proof_psiDet_ret (D : Finset 𝔸) (z : Z) (h : W) :
    psiDet M Z D (Tree.ret z : Tree S.R Z) h := by
  rw [proof_psiDet_iff]
  intro g w _
  refine ⟨M.not_faults_ret, Or.inr ⟨Res.mk ∅ (z, w), ⟨∅, z, w, Exits.ret z w, rfl⟩,
    M.not_diverges_ret, ?_⟩⟩
  rintro o ⟨B, y, w', hx, rfl⟩
  obtain ⟨rfl, rfl, rfl⟩ := M.exits_ret_iff.1 hx
  rfl

theorem proof_psiDet_frame {D : Finset 𝔸} {c : Tree S.R Z} {h g w : W} (hc : psiDet M Z D c h)
    (hj : Join h g w) : psiDet M Z D c w := by
  rw [proof_psiDet_iff] at hc ⊢
  intro g' w' hj'
  obtain ⟨gg', -, hjw⟩ := join_assoc hj hj'
  exact hc gg' w' hjw

theorem proof_psiDet_bind (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) {D : Finset 𝔸} {c : Tree S.R Z} {k : Z → Tree S.R Z'} {h : W}
    (hs : Supports (↑D : Set 𝔸) c) (hk : FunSupports (↑D : Set 𝔸) k) (hc : psiDet M Z D c h)
    (hend : ∀ D' z h', M.SegEnd D c h D' z h' → psiDet M Z' D' (k z) h') :
    psiDet M Z' D (Tree.bind c k) h := by
  rw [proof_psiDet_iff]
  intro g w hj
  obtain ⟨hnf, hr⟩ := OneOut.bind hE hI hs hk (D := D ∪ supp g) Finset.subset_union_left
    (proof_psiDet_iff.1 hc g w hj) (fun B₁ x w₁ hex hdis => by
      obtain ⟨D₁, h₁, -, hj₁, hΦ⟩ := hex.proof_of_segEnd hE hW hP
        (Φ := fun D' z h' => psiDet M Z' D' (k z) h')
        (fun π D' z h' hπ hz => by
          have := proof_psiDet_smul hE π hz
          rwa [hk π fun a ha => hπ a (Finset.mem_union_left _ (Finset.mem_coe.1 ha))] at this)
        hs (proof_psiDet_safe hc) hj hend subset_rfl hdis
      exact proof_psiDet_iff.1 hΦ g w₁ hj₁)
  refine ⟨hnf, ?_⟩
  rcases hr with h1 | ⟨B₁, x, w₁, B₂, y, w₂, -, -, -, h5, h6, h7⟩
  · exact Or.inl h1
  · exact Or.inr ⟨_, h5, h6, h7⟩

theorem proof_psiDet_dagger (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) {f : X → Tree S.R (Y ⊕ X)} {I : Finset 𝔸 → X → W → Prop}
    {D₀ : Finset 𝔸} (hf : FunSupports (↑D₀ : Set 𝔸) f)
    (H : ∀ D x h, D₀ ⊆ D → I D x h → Supports (↑D : Set 𝔸) (f x) ∧
      psiDet M (Y ⊕ X) D (f x) h ∧
      ∀ D' x' h', M.SegEnd D (f x) h D' (Sum.inr x') h' → I D' x' h')
    (D : Finset 𝔸) (x : X) (h : W) (hD : D₀ ⊆ D) (hx : I D x h) :
    psiDet M Y D (Tree.dagger f x) h := by
  have hsmul : ∀ (π : FinPerm 𝔸) (D : Finset 𝔸) (c : Tree S.R (Y ⊕ X)) (h : W),
      psiDet M (Y ⊕ X) D c h → psiDet M (Y ⊕ X) (D.map π.toEmbedding) (π • c) (π • h) :=
    fun π _ _ _ hc => proof_psiDet_smul hE π hc
  have hQ : Supports (↑(∅ : Finset 𝔸) : Set 𝔸) (Set.univ : Set (Y × W)) :=
    supports_set fun _ _ _ _ => trivial
  have hdet := Det.dagger hE hI hf hQ (proof_loopInv_supports_sumPost (Y := Y) I D₀)
    (proof_loopInv_triple hE hW hP (fun _ _ _ hc => proof_psiDet_safe hc)
      (fun _ _ _ _ _ hc hj => proof_psiDet_frame hc hj) hsmul hf H)
    (fun x h hh g w hj => by
      obtain ⟨D, -, -, hΨ, -⟩ := proof_loopInv_round hE hsmul hf H hh
      exact proof_psiDet_iff.1 hΨ g w hj) x
  exact hdet.mono fun h₀ hh => by
    obtain rfl : h₀ = h := hh
    exact proof_mem_loopInv hD hx

theorem proof_segLaws_det (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) : M.SegLaws (psiDet M) where
  safe := proof_psiDet_safe
  ret := proof_psiDet_ret
  frame := proof_psiDet_frame
  bind := proof_psiDet_bind hE hI hW hP
  dagger := proof_psiDet_dagger hE hI hW hP

theorem AExits.proof_exits_alone (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a) {E : Env 𝔸 W}
    {D : Finset 𝔸} {c : Tree S.R Z} {h h' : W} {q q'' : E.Q} {B N : Finset 𝔸} {x : Z}
    (hnf : ¬ M.Faults c h) (e : M.AExits E D c h q B N x h' q'') : M.Exits c h B x h' := by
  induction e with
  | ret D x h q => exact Exits.ret x h
  | @step D c c' h h₁ w w' h'' q q'' B B' N x hw hs hw' _ _ ih =>
    have halone : M.Step c h B c' h₁ :=
      (persInv_acts hW (𝒜 := fun _ : S.Act => True) (X := Z) fun a _ => hP a).step_alone
        ⟨acts_true _, hnf⟩ hw hs hw'
    exact Exits.step halone (ih fun hf => hnf (Halts.step halone hf))
  | move _ _ _ _ _ ih => exact ih hnf

end Machine

end SSA
