module

public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValid.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolForget.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDNames.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolValidForget.lean
   Revision 0073283811a26494f0d9949b79fb87b73d97a6fe. See docs/ssa/ssa-v2/krishnaswami-pool-laws.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {o : Option Fml}
  {σ : Cfg 𝔸 S W Fml X}

theorem ThrFault.proof_smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (h : ThrFault M sem D c p o) :
    ThrFault M sem (D.map π.toEmbedding) (π • c) (π • p) (π • o) := by
  have hinv : ∀ (φ : Fml) (r : Part 𝔸 W Fml), r ∈ sem (π • φ) → π⁻¹ • r ∈ sem φ :=
    fun φ r hr => by
      have := hsem π⁻¹ _ _ hr
      rwa [inv_smul_smul] at this
  have hback : ∀ {x y z : Part 𝔸 W Fml}, Join x y (π • z) → Join (π⁻¹ • x) (π⁻¹ • y) z :=
    fun h => by
      have := NomSepAlg.join_smul π⁻¹ h
      rwa [inv_smul_smul] at this
  cases h with
  | @act k v κ g w hc hj hn =>
    subst hc
    refine .act (Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inl k) v κ) (NomSepAlg.join_smul π hj) ?_
    have h1 : M.step ⟨k, π • v⟩ (π • w) = (M.step ⟨k, v⟩ w).map fun O => (π • ·) '' O :=
      hE π ⟨k, v⟩ w
    rw [hn] at h1
    exact h1
  | @frame k v κ g w B b w' hc hj hst hd hn =>
    subst hc
    exact .frame (Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inl k) v κ) (NomSepAlg.join_smul π hj) (hst.smul hE π)
      ((Finset.disjoint_map _).2 hd) fun h' hj' => hn (π⁻¹ • h') (by
        have := NomSepAlg.join_smul π⁻¹ hj'
        rwa [inv_smul_smul, inv_smul_smul] at this)
  | @fork P Q κ hc hn =>
    subst hc
    refine .fork (P := π • P) (Q := π • Q) (Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inr .fork) (P, Q) κ) ?_
    rintro ⟨hP, pc, pp, hpc, hj⟩
    refine hn ⟨?_, π⁻¹ • pc, π⁻¹ • pp, hinv _ _ hpc, hback hj⟩
    have := hP.smul hsem π⁻¹
    rwa [inv_smul_smul] at this
  | @stop κ hc hn =>
    subst hc
    refine .stop (Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inr .stop) PUnit.unit κ) fun Q hQ hp => ?_
    cases o with
    | none => cases hQ
    | some Q₀ =>
      obtain rfl : π • Q₀ = Q := Option.some.inj hQ
      exact hn Q₀ rfl (by
        have := hinv _ _ hp
        rwa [inv_smul_smul] at this)
  | @join a κ hc hn =>
    subst hc
    refine .join (a := π a) (Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inr .join) a κ) ?_
    rintro ⟨Q, p₀, hj⟩
    refine hn ⟨π⁻¹ • Q, π⁻¹ • p₀, ?_⟩
    have := hback hj
    rwa [smul_hdl, FinPerm.inv_apply_self] at this
  | @detach a κ hc hn =>
    subst hc
    refine .detach (a := π a) (Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inr .detach) a κ) ?_
    rintro ⟨Q, p₀, hj, hQ⟩
    refine hn ⟨π⁻¹ • Q, π⁻¹ • p₀, ?_, fun pq hpq => ?_⟩
    · have := hback hj
      rwa [smul_hdl, FinPerm.inv_apply_self] at this
    · have h1 := hsem π _ _ hpq
      rw [smul_inv_smul] at h1
      have h2 := hQ _ h1
      rw [← inv_smul_smul π pq, h2, NomSepAlg.smul_emp]
  | @newlock R κ hc hn =>
    subst hc
    refine .newlock (R := π • R) (Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inr .newlock) R κ) ?_
    rintro ⟨hP, pR, p₀, hpR, hj⟩
    refine hn ⟨?_, π⁻¹ • pR, π⁻¹ • p₀, hinv _ _ hpR, hback hj⟩
    have := hP.smul hsem π⁻¹
    rwa [inv_smul_smul] at this
  | @acquire ℓ κ hc hn =>
    subst hc
    refine .acquire (ℓ := π ℓ) (Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inr .acquire) ℓ κ) ?_
    rintro ⟨cl, p₀, hh, hj⟩
    refine hn ⟨π⁻¹ • cl, π⁻¹ • p₀, hh, ?_⟩
    have := hback hj
    rwa [smul_cell, FinPerm.inv_apply_self] at this
  | @release ℓ κ hc hn =>
    subst hc
    refine .release (ℓ := π ℓ) (Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inr .release) ℓ κ) ?_
    rintro ⟨cl, p₀, pR, p₁, hh, hj, hpR, hj₁⟩
    refine hn ⟨π⁻¹ • cl, π⁻¹ • p₀, π⁻¹ • pR, π⁻¹ • p₁, hh, ?_, hsem π⁻¹ _ _ hpR,
      NomSepAlg.join_smul π⁻¹ hj₁⟩
    have := hback hj
    rwa [smul_cell, FinPerm.inv_apply_self] at this
  | @destroy ℓ κ hc hn =>
    subst hc
    refine .destroy (ℓ := π ℓ) (Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inr .destroy) ℓ κ) ?_
    rintro ⟨R, p₀, hj⟩
    refine hn ⟨π⁻¹ • R, π⁻¹ • p₀, ?_⟩
    have := hback hj
    rw [smul_cell, FinPerm.inv_apply_self] at this
    exact this

theorem ThrFault.proof_more (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    (hc : Supports (↑D : Set 𝔸) c) (s : Finset 𝔸) (h : ThrFault M sem D c p o) :
    ThrFault M sem (D ∪ s) c p o := by
  cases h with
  | act hc' hj hn => exact .act hc' hj hn
  | @frame k v κ g w B b w' hc' hj hst hd hn =>
    subst hc'
    have hBw : Disjoint B (supp w) := by
      obtain ⟨O, -, -, -, hd'⟩ := hst
      exact hd'
    obtain ⟨ρ, hρ, hρs⟩ := exists_fresh_perm B (D ∪ supp w) (D ∪ s)
      (Finset.disjoint_union_right.2 ⟨hd, hBw⟩)
    have hv : (ρ • v : S.Arg k) = v :=
      Machine.supports_arg (Tree.supports_node_act hc) ρ fun a ha =>
        hρ a (Finset.mem_union_left _ (Finset.mem_coe.1 ha))
    have hw : ρ • w = w := smul_eq_of_fixes_supp fun a ha => hρ a (Finset.mem_union_right _ ha)
    have hg : ρ • g = g := smul_eq_of_fixes_supp fun a ha =>
      hρ a (Finset.mem_union_right _ (by
        rw [hW _ _ _ hj]
        exact Finset.mem_union_right _ ha))
    have hst' : M.ActStep ⟨k, v⟩ w (B.map ρ.toEmbedding) (ρ • b) (ρ • w') := by
      have := hst.smul hE ρ
      rwa [hv, hw] at this
    exact .frame rfl hj hst' hρs fun h' hj' => hn (ρ⁻¹ • h') (by
      have := NomSepAlg.join_smul ρ⁻¹ hj'
      rwa [inv_smul_smul, inv_smul_eq_iff.2 hg.symm] at this)
  | fork hc' hn => exact .fork hc' hn
  | stop hc' hn => exact .stop hc' hn
  | join hc' hn => exact .join hc' hn
  | detach hc' hn => exact .detach hc' hn
  | newlock hc' hn => exact .newlock hc' hn
  | acquire hc' hn => exact .acquire hc' hn
  | release hc' hn => exact .release hc' hn
  | destroy hc' hn => exact .destroy hc' hn

theorem LFault.proof_rename (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (s : Finset 𝔸)
    (hsup : ∀ t c p, σ.pool.val t = some (c, p) → Supports (↑D : Set 𝔸) c)
    (h : LFault M sem D σ) : LFault M sem (D.map π.toEmbedding ∪ s) (π • σ) := by
  obtain ⟨t, c, p, ht, hf⟩ := h
  refine ⟨π t, π • c, π • p, FMap.smul_val_of_some π ht, ?_⟩
  have h1 := ((hf.proof_more hE hW (hsup t c p ht) (s.map π⁻¹.toEmbedding)).proof_smul hE hsem π)
  rw [Finset.map_union, ← map_mul_perm, mul_inv_cancel,
    FinPerm.map_eq_of_fixes (π := (1 : FinPerm 𝔸)) fun _ _ => rfl, Cfg.smul_tok_val] at h1
  exact h1

variable {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

theorem ValidRuns.proof_forget (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {s : Finset 𝔸} (hc : Supports (↑D : Set 𝔸) c)
    (hPost : ∀ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) → ∀ (D' : Finset 𝔸) (x : X)
      (r : Part 𝔸 W Fml), (π • x, π • r) ∈ Post (D'.map π.toEmbedding ∪ s) → (x, r) ∈ Post D')
    (hSp : ∀ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) → ∀ (D' : Finset 𝔸) (r : Part 𝔸 W Fml),
      π • r ∈ Sp (D'.map π.toEmbedding ∪ s) → r ∈ Sp D')
    (hv : ValidRuns M sem Post Sp (D ∪ s) c p) : ValidRuns M sem Post Sp D c p := by
  refine ⟨hc, fun E _ D₁ q t T o hD hSt hSo hF D' σ' q' hr => ?_⟩
  have hK := hSt.known (hc.mono (Finset.coe_subset.2 hD))
  have hR₀ : MoreRel E D₁ s (D₁, Cfg.one T t c p o, q) (D₁ ∪ s, Cfg.one T t c p o, q) := by
    refine ⟨Finset.Subset.refl _, hK, 1, fun _ _ => rfl, ?_⟩
    show (D₁ ∪ s, Cfg.one T t c p o, q) =
      (D₁.map (1 : FinPerm 𝔸).toEmbedding ∪ s, (1 : FinPerm 𝔸) • Cfg.one T t c p o,
        (1 : FinPerm 𝔸) • q)
    rw [FinPerm.map_eq_of_fixes fun _ _ => rfl, one_smul, one_smul]
  obtain ⟨v', hr', -, hK', π, hπ, rfl⟩ := (more_sim hW hE hsem hSt.env s).reach hR₀ hr
  have hok := hv.runs E (D₁ ∪ s) q t T o (Finset.union_subset_union_left hD)
    (hSt.mono Finset.subset_union_left) hSo hF _ _ _ hr'
  have hπD : ∀ a ∈ D, π a = a := fun a ha => hπ a (hD ha)
  have hπt : π t = t := hπ t hSt.id
  refine ⟨fun hf => hok.nofault (hf.proof_rename hE hW hsem π s fun t c p ht =>
    (Cfg.supports_thr hK'.pool ht).2.1), fun s₁ x r ho => ?_, fun κ r ht => ?_⟩
  · have ho' : (π • σ').out.val (π s₁) = some (π • x, π • r) := FMap.smul_val_of_some π ho
    obtain ⟨e, hm⟩ := hok.out _ _ _ ho'
    exact ⟨π.injective (e.trans hπt.symm), hPost π hπD D' x r hm⟩
  · have ht' := Cfg.pool_smul_node π ht
    rw [hπt] at ht'
    exact hSp π hπD D' r (hok.stop _ _ ht')

theorem ValidRuns.proof_forget_const (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {s : Finset 𝔸} {Q₀ : Set (X × Part 𝔸 W Fml)} {S₀ : Set (Part 𝔸 W Fml)}
    (hc : Supports (↑D : Set 𝔸) c) (hQ : Supports (↑D : Set 𝔸) Q₀)
    (hS : Supports (↑D : Set 𝔸) S₀)
    (hv : ValidRuns M sem (fun _ => Q₀) (fun _ => S₀) (D ∪ s) c p) :
    ValidRuns M sem (fun _ => Q₀) (fun _ => S₀) D c p := by
  have hi : ∀ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) → ∀ a ∈ (↑D : Set 𝔸), π⁻¹ a = a :=
    fun π hπ a ha => FinPerm.inv_apply_of_fixes (hπ a (Finset.mem_coe.1 ha))
  refine hv.proof_forget hW hE hsem hc (fun π hπ D' x r hm => ?_) (fun π hπ D' r hm => ?_)
  · have h1 : π⁻¹ • (π • ((x, r) : X × Part 𝔸 W Fml)) ∈ π⁻¹ • Q₀ := Set.smul_mem_smul_set hm
    rwa [inv_smul_smul, hQ π⁻¹ (hi π hπ)] at h1
  · have h1 : π⁻¹ • (π • r) ∈ π⁻¹ • S₀ := Set.smul_mem_smul_set hm
    rwa [inv_smul_smul, hS π⁻¹ (hi π hπ)] at h1

end Pool

end SSA
