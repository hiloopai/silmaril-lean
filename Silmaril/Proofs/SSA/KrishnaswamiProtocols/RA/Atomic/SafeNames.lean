module

public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.SafeNames.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/SafeNames.lean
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

section Laws

variable {E : XFam 𝔸 S Mem Fml}

theorem XOld.proof_smul_inv {c : Tree (thrSigF 𝔸 Fml S).R X} (ho : XOld E c) (π : FinPerm 𝔸) :
    XOld E (π⁻¹ • c) := fun k v κ e => by
  have e1 : c = π • Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ := by
    rw [← e, smul_inv_smul]
  exact ho k _ _ (e1.trans (Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inl k) v κ))

section Smul

variable {Q Q' : RPostQ 𝔸 Mem Fml X} {Sp Sp' : RPostS 𝔸 Mem Fml} {D D' : Finset 𝔸}
  {V V' : RA.View 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 Mem Fml}

theorem RSafeX.proof_cast (hs : RSafeX MR semR E Q Sp D V c p) (hD : D = D') (hV : V = V')
    (hc : c = c') (hp : p = p') : RSafeX MR semR E Q Sp D' V' c' p' := by
  subst hD hV hc hp
  exact hs

theorem RSafeX.proof_smul (hE : MR.Equivariant) (hEq : XFam.Equiv E)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (V : RA.View 𝔸) (p : Part 𝔸 Mem Fml), p ∈ semR φ V →
      π • p ∈ semR (π • φ) (π • V))
    (π : FinPerm 𝔸)
    (hQ : ∀ D₁ y, y ∈ Q D₁ → π • y ∈ Q' (D₁.map π.toEmbedding))
    (hSp : ∀ D₁ y, y ∈ Sp D₁ → π • y ∈ Sp' (D₁.map π.toEmbedding))
    (hs : RSafeX MR semR E Q Sp D V c p) :
    RSafeX MR semR E Q' Sp' (D.map π.toEmbedding) (π • V) (π • c) (π • p) := by
  refine RSafeX.coind (R := fun Q' Sp' D' V' c' p' => ∃ (Q : RPostQ 𝔸 Mem Fml X)
      (Sp : RPostS 𝔸 Mem Fml),
      (∀ D₁ y, y ∈ Q D₁ → π • y ∈ Q' (D₁.map π.toEmbedding)) ∧
      (∀ D₁ y, y ∈ Sp D₁ → π • y ∈ Sp' (D₁.map π.toEmbedding)) ∧
      RSafeX MR semR E Q Sp (D'.map π⁻¹.toEmbedding) (π⁻¹ • V') (π⁻¹ • c') (π⁻¹ • p')) ?_
    ⟨Q, Sp, hQ, hSp, hs.proof_cast (FinPerm.map_map_inv π D).symm (inv_smul_smul π V).symm
      (inv_smul_smul π c).symm (inv_smul_smul π p).symm⟩
  clear hQ hSp hs
  rintro Q' Sp' D' V' c' p' ⟨Q, Sp, hQ, hSp, hs⟩
  have hF := hs.unfold
  exact
    { sup := by
        have := supports_map_smul π hF.sup
        rwa [FinPerm.map_inv_map, smul_inv_smul] at this
      view := by
        have := hF.view
        rw [← map_supp] at this
        exact Finset.map_subset_map.1 this
      old := fun ho => (hF.old (ho.proof_smul_inv π)).smul_map hE hsem π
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
      extra := fun k v κ C e hC => by
        have e' : π⁻¹ • c' = Tree.node (⟨.inl k, π⁻¹ • v⟩ : (thrSigF 𝔸 Fml S).Act)
            fun r => π⁻¹ • κ (π • r) := by
          rw [e]
          exact Tree.smul_inv_node_mk π _ _ κ
        have h1 := hEq k C hC π (hF.extra k (π⁻¹ • v) _ C e' hC)
        have h2 : C.holds v D' V' p' fun D₁ V₁ b p₁ =>
            RSafeX MR semR E Q Sp (D₁.map π⁻¹.toEmbedding) (π⁻¹ • V₁)
              (π⁻¹ • κ (π • π⁻¹ • b)) (π⁻¹ • p₁) := by
          have e1 : (D'.map π⁻¹.toEmbedding).map π.toEmbedding = D' := FinPerm.map_inv_map π D'
          have e2 : π • π⁻¹ • v = v := smul_inv_smul π v
          have e3 : π • π⁻¹ • V' = V' := smul_inv_smul π V'
          have e4 : π • π⁻¹ • p' = p' := smul_inv_smul π p'
          rw [e1, e2, e3, e4] at h1
          exact h1
        exact C.mono (fun D₁ V₁ b p₁ hr => ⟨Q, Sp, hQ, hSp,
          hr.proof_cast rfl rfl (by rw [smul_inv_smul]) rfl⟩) h2 }

end Smul

section Names

variable {Q : RPostQ 𝔸 Mem Fml X} {Sp : RPostS 𝔸 Mem Fml} {D : Finset 𝔸} {V : RA.View 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}

theorem RSafeX.proof_names (hW1 : NomSepAlg.W1 𝔸 Mem) (hN : XFam.Names E)
    (hs : RSafeX MR semR E Q Sp D V c p) (hp : supp p ⊆ D) :
    RSafeX MR semR E (fun D => {y | y ∈ Q D ∧ supp y.2.2 ⊆ D})
      (fun D => {y | y ∈ Sp D ∧ supp y.2 ⊆ D}) D V c p := by
  refine RSafeX.coind (R := fun Q' Sp' D V c p => RSafeX MR semR E Q' Sp' D V c p ∨
    ∃ (Q : RPostQ 𝔸 Mem Fml X) (Sp : RPostS 𝔸 Mem Fml),
      Q' = (fun D => {y | y ∈ Q D ∧ supp y.2.2 ⊆ D}) ∧
      Sp' = (fun D => {y | y ∈ Sp D ∧ supp y.2 ⊆ D}) ∧ supp p ⊆ D ∧
      RSafeX MR semR E Q Sp D V c p) ?_ (Or.inr ⟨Q, Sp, rfl, rfl, hp, hs⟩)
  clear hs hp
  rintro Q' Sp' D V c p (hs | ⟨Q, Sp, rfl, rfl, hp, hs⟩)
  · exact hs.unfold.mono fun _ _ _ _ _ _ h => Or.inl h
  have hF := hs.unfold
  exact
    { sup := hF.sup
      view := hF.view
      old := fun ho => (hF.old ho).names_map hW1 hp
        (fun _ _ _ _ hp' h => Or.inr ⟨Q, Sp, rfl, rfl, hp', h⟩)
        (fun _ _ _ _ _ h => Or.inl h)
      extra := fun k v κ C e hC => by
        subst e
        have hv : supp (𝔸 := 𝔸) v ⊆ D :=
          supp_subset (Machine.supports_arg (S' := thrSigF 𝔸 Fml S) (k := .inl k)
            (Tree.supports_node_act hF.sup))
        exact C.mono (fun _ _ _ _ ⟨hp', h⟩ => Or.inr ⟨Q, Sp, rfl, rfl, hp', h⟩)
          (hN k C hC hv hF.view hp (hF.extra k v κ C rfl hC)) }

end Names

theorem RSafeX.proof_forget_names (hE : MR.Equivariant) (hW1 : NomSepAlg.W1 𝔸 Mem)
    (hEq : XFam.Equiv E) (hFg : XFam.Forget E)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (V : RA.View 𝔸) (p : Part 𝔸 Mem Fml), p ∈ semR φ V →
      π • p ∈ semR (π • φ) (π • V))
    {Q₀ : Set (X × RA.View 𝔸 × Part 𝔸 Mem Fml)} {S₀ : Set (RA.View 𝔸 × Part 𝔸 Mem Fml)}
    {D s : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}
    (hQ : Supports (↑D : Set 𝔸) Q₀) (hS : Supports (↑D : Set 𝔸) S₀)
    (hc : Supports (↑D : Set 𝔸) c) (hV : supp (𝔸 := 𝔸) V ⊆ D) (hp : supp p ⊆ D)
    (hs : RSafeX MR semR E (fun _ => Q₀) (fun _ => S₀) (D ∪ s) V c p) :
    RSafeX MR semR E (namesPostR Q₀) (namesStopR S₀) D V c p := by
  refine RSafeX.coind (R := fun Q' Sp' D V c p =>
      ∃ (Q₀ : Set (X × RA.View 𝔸 × Part 𝔸 Mem Fml)) (S₀ : Set (RA.View 𝔸 × Part 𝔸 Mem Fml))
        (s : Finset 𝔸), (∀ D', namesPostR Q₀ D' ⊆ Q' D') ∧ (∀ D', namesStopR S₀ D' ⊆ Sp' D') ∧
        Supports (↑D : Set 𝔸) Q₀ ∧ Supports (↑D : Set 𝔸) S₀ ∧ Supports (↑D : Set 𝔸) c ∧
        supp (𝔸 := 𝔸) V ⊆ D ∧ supp p ⊆ D ∧
        RSafeX MR semR E (fun _ => Q₀) (fun _ => S₀) (D ∪ s) V c p) ?_
    ⟨Q₀, S₀, s, fun _ => subset_rfl, fun _ => subset_rfl, hQ, hS, hc, hV, hp, hs⟩
  clear hQ hS hc hV hp hs
  rintro Q' Sp' D V c p ⟨Q₀, S₀, s, hQ', hS', hQ, hS, hc, hV, hp, hs⟩
  have hF := hs.unfold
  exact
    { sup := hc
      view := hV
      old := fun ho => (hF.old ho).forget_map hE hW1 (hQ' D) (hS' D) hc hV hp
        (fun D₁ s₁ V₁ c₁ p₁ hsub hc₁ hV₁ hp₁ hr => ⟨Q₀, S₀, s₁, hQ', hS',
          supports_mono hsub hQ, supports_mono hsub hS, hc₁, hV₁, hp₁, hr⟩)
        (fun σ hσ D₀ V₀ c₀ p₀ D₁ s₁ V₁ c₁ p₁ eD eV ec ep hsub hc₁ hV₁ hp₁ hr => by
          have hσc : ∀ a ∈ (↑D : Set 𝔸), σ a = a := fun a ha => hσ a (Finset.mem_coe.1 ha)
          exact ⟨Q₀, S₀, s₁, hQ', hS', supports_mono hsub hQ, supports_mono hsub hS, hc₁, hV₁,
            hp₁, (hr.proof_smul hE hEq hsem σ (Q' := fun _ => Q₀) (Sp' := fun _ => S₀)
              (fun _ _ hy => hQ.smul_mem hσc hy) (fun _ _ hy => hS.smul_mem hσc hy)).proof_cast
              eD eV ec ep⟩)
        (fun Qf hQf σ hσ D₀ V₀ c₀ p₀ D₁ s₁ V₁ c₁ p₁ eD eV ec ep hsub hc₁ hV₁ hp₁ hr => by
          have hQfσ : σ • Qf = Qf := smul_eq_of_fixes_supp fun y hy => hσ y (hQf hy)
          refine ⟨∅, {y | y.2 ∈ semR Qf y.1}, s₁, fun _ _ hy => hy.1.elim, fun _ _ hy => hy.1,
            supports_set fun _ _ _ h' => h'.elim, ?_, hc₁, hV₁, hp₁,
            (hr.proof_smul hE hEq hsem σ (Q' := fun _ => ∅)
              (Sp' := fun _ => {y | y.2 ∈ semR Qf y.1}) (fun _ _ h' => False.elim h')
              (fun _ y hy => by
                have := hsem σ Qf y.1 y.2 hy
                rwa [hQfσ] at this)).proof_cast eD eV ec ep⟩
          refine supports_set fun τ hτ y hy => ?_
          have := hsem τ Qf y.1 y.2 hy
          rwa [smul_eq_of_fixes_supp fun z hz =>
            hτ z (Finset.mem_coe.2 (hsub (hQf hz)))] at this)
      extra := fun k v κ C e hC => by
        subst e
        have hv : supp (𝔸 := 𝔸) v ⊆ D :=
          supp_subset (Machine.supports_arg (S' := thrSigF 𝔸 Fml S) (k := .inl k)
            (Tree.supports_node_act hc))
        have hK : ∀ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) → ∀ D₁ V₁ b p₁,
            RSafeX MR semR E (fun _ => Q₀) (fun _ => S₀) D₁ V₁ (κ b) p₁ →
            RSafeX MR semR E (fun _ => Q₀) (fun _ => S₀) (D₁.map π.toEmbedding) (π • V₁)
              (κ (π • b)) (π • p₁) := fun π hπ D₁ V₁ b p₁ hr => by
          have hπc : ∀ a ∈ (↑D : Set 𝔸), π a = a := fun a ha => hπ a (Finset.mem_coe.1 ha)
          exact (hr.proof_smul hE hEq hsem π (Q' := fun _ => Q₀) (Sp' := fun _ => S₀)
            (fun _ _ hy => hQ.smul_mem hπc hy) (fun _ _ hy => hS.smul_mem hπc hy)).proof_cast rfl rfl
            (Tree.smul_sub_of_supports hc hπc _) rfl
        exact C.mono (fun D' V' b p' ⟨hDD, hb, hV', hp', s', hr⟩ =>
            have hb' : Supports (↑D' : Set 𝔸) (b : S.Ret k) :=
              supports_mono (Finset.coe_subset.2 hb) (supp_supports b)
            ⟨Q₀, S₀, s', hQ', hS', supports_mono hDD hQ, supports_mono hDD hS,
              Tree.supports_sub_of_supports hc hDD hb', hV', hp', hr⟩)
          (hFg k C hC hv hV hp hK (hF.extra k v κ C rfl hC)) }

end Laws

end RAV

end SSA
