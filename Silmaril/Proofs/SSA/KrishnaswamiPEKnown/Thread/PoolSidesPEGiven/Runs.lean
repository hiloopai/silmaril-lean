module

public import Silmaril.SSA.KrishnaswamiPEKnown.Thread.PoolSidesPEKnown.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSidesPEGiven.lean
   Revision eacde6ef2bf24484bb990e54ee63f9546111c73c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Veacde6ef.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.Vc314fd3e.SC.Pool
open _root_.SSA.V710257e1.SC.Pool (SafeActs)
open _root_.SSA.SC.Pool.Script (Mv)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

theorem sdCut.proof_reach_sdSys
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {L : SSA.Pool.Env 𝔸 W Fml X} {π : FinPerm 𝔸}
    {v w : (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) × Finset 𝔸 × Finset 𝔸}
    (h : (sdCut M sem L π).Reach v w) : (sdSys M sem L).Reach v w := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ ht ih =>
    exact ih.tail (ht.elim (fun h => Or.inl h.1) fun ⟨acc, h⟩ => Or.inr ⟨acc, h.1⟩)

theorem sdSys.proof_reach_sys
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {L : SSA.Pool.Env 𝔸 W Fml X}
    {v w : (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) × Finset 𝔸 × Finset 𝔸}
    (h : (sdSys M sem L).Reach v w) : (sys M sem L).Reach v.1 w.1 := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ ht ih =>
    exact ih.tail (ht.elim (fun h => Or.inl h.1) fun ⟨acc, h⟩ => Or.inr ⟨acc, h.1⟩)

theorem proof_sys_reach_mono
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {L : SSA.Pool.Env 𝔸 W Fml X} {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q}
    (h : (sys M sem L).Reach s s') : s.1 ⊆ s'.1 := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | @tail v₁ v₂ _ ht ih =>
    obtain ⟨D₁, σ₁, q₁⟩ := v₁
    obtain ⟨D₂, σ₂, q₂⟩ := v₂
    rcases ht with hs | ⟨acc, hm⟩
    · have hs' : EStep M sem L.part (D₁, σ₁, q₁) (D₂, σ₂, q₂) := hs
      cases hs' with
      | mk _ _ _ => exact ih.trans (Finset.subset_union_left.trans Finset.subset_union_left)
    · have hm' : EMove sem L.part (fun q B N l q' => L.move q B N l acc q') (D₁, σ₁, q₁)
          (D₂, σ₂, q₂) := hm
      cases hm' with
      | mk _ _ _ _ _ => exact ih.trans (Finset.subset_union_left.trans Finset.subset_union_left)

theorem proof_sys_reach_fits
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {L : SSA.Pool.Env 𝔸 W Fml X} {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q}
    (h : (sys M sem L).Reach s s') (hF : Fits sem s.2.1 (L.part s.2.2)) :
    Fits sem s'.2.1 (L.part s'.2.2) := by
  induction h with
  | refl => exact hF
  | @tail v₁ v₂ _ ht ih =>
    obtain ⟨D₁, σ₁, q₁⟩ := v₁
    obtain ⟨D₂, σ₂, q₂⟩ := v₂
    rcases ht with hs | ⟨acc, hm⟩
    · have hs' : EStep M sem L.part (D₁, σ₁, q₁) (D₂, σ₂, q₂) := hs
      cases hs' with
      | mk hFit hst _ => exact hst.fits ⟨_, hFit⟩
    · have hm' : EMove sem L.part (fun q B N l q' => L.move q B N l acc q') (D₁, σ₁, q₁)
          (D₂, σ₂, q₂) := hm
      cases hm' with
      | mk _ _ _ hfit _ => exact hfit

theorem OkAt.proof_safeActs
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {t : 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} (h : OkAt M sem Post Sp t D σ) :
    SafeActs M σ := by
  intro t₁ k v κ p ht hn
  exact h.nofault ⟨t₁, _, p, ht, ThrFault.act rfl (join_emp p.1) (by rw [hn])⟩

theorem proof_mem_supp_of_swap_ne {A : Type*} [Nominal 𝔸 A] {u u' : 𝔸} {x : A}
    (h : FinPerm.swap u u' • x ≠ x) (hu' : u' ∉ supp (𝔸 := 𝔸) x) : u ∈ supp (𝔸 := 𝔸) x := by
  by_contra hu
  exact h (smul_eq_of_fixes_supp fun a ha => FinPerm.swap_apply_of_ne_of_ne
    (fun e => hu (e ▸ ha)) (fun e => hu' (e ▸ ha)))

theorem proof_supp_lk_part {s : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} (h : Supports (↑s : Set 𝔸) σ) {ℓ : 𝔸}
    {e : Fml × LockE (Part 𝔸 W Fml)} (he : σ.lk.val ℓ = some e) : supp (𝔸 := 𝔸) e.2.part ⊆ s := by
  obtain ⟨R, le⟩ := e
  have h1 := (Tbl.supports_lk (Cfg.supports_tbl h) he).2.2
  cases le with
  | free r => exact LockE.supp_of_free h1
  | held => show supp (𝔸 := 𝔸) (emp : Part 𝔸 W Fml) ⊆ s; rw [supp_emp]; exact Finset.empty_subset _

theorem proof_supp_th_part {s : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} (h : Supports (↑s : Set 𝔸) σ) {a : 𝔸}
    {e : Fml × ThrE (Part 𝔸 W Fml)} (he : σ.th.val a = some e) : supp (𝔸 := 𝔸) e.2.part ⊆ s := by
  obtain ⟨Q, te⟩ := e
  have h1 := (Tbl.supports_th (Cfg.supports_tbl h) he).2.2
  cases te with
  | stopped r => exact ThrE.supp_of_stopped h1
  | running => show supp (𝔸 := 𝔸) (emp : Part 𝔸 W Fml) ⊆ s; rw [supp_emp]; exact Finset.empty_subset _

theorem proof_cross_step {Q : Type u} {u u' : 𝔸}
    {v v' : (Finset 𝔸 × Cfg 𝔸 S W Fml X × Q) × Finset 𝔸 × Finset 𝔸}
    (hnot : ¬ StepFix (FinPerm.swap u u') v v') (hK : Supports (↑v.1.1 : Set 𝔸) v.1.2.1)
    (hu' : u' ∉ v.1.1) :
    (∃ ℓ, ℓ ∉ v.2.1 ∧ v'.1.2.1.lk.val ℓ ≠ v.1.2.1.lk.val ℓ ∧
        ∃ e, v.1.2.1.lk.val ℓ = some e ∧ u ∈ supp (𝔸 := 𝔸) e.2.part) ∨
      ∃ a, a ∉ v.2.2 ∧ v'.1.2.1.th.val a ≠ v.1.2.1.th.val a ∧
        ∃ e, v.1.2.1.th.val a = some e ∧ u ∈ supp (𝔸 := 𝔸) e.2.part := by
  unfold StepFix at hnot
  by_cases h1 : ∀ ℓ, ℓ ∉ v.2.1 → v'.1.2.1.lk.val ℓ ≠ v.1.2.1.lk.val ℓ →
      ∀ e, v.1.2.1.lk.val ℓ = some e → FinPerm.swap u u' • e.2.part = e.2.part
  · right
    have h2 : ¬ ∀ a, a ∉ v.2.2 → v'.1.2.1.th.val a ≠ v.1.2.1.th.val a →
        ∀ e, v.1.2.1.th.val a = some e → FinPerm.swap u u' • e.2.part = e.2.part :=
      fun h2 => hnot ⟨h1, h2⟩
    push Not at h2
    obtain ⟨a, ha, hne, e, he, hπ⟩ := h2
    exact ⟨a, ha, hne, e, he, proof_mem_supp_of_swap_ne hπ fun hx => hu' (proof_supp_th_part hK he hx)⟩
  · left
    push Not at h1
    obtain ⟨ℓ, hℓ, hne, e, he, hπ⟩ := h1
    exact ⟨ℓ, hℓ, hne, e, he, proof_mem_supp_of_swap_ne hπ fun hx => hu' (proof_supp_lk_part hK he hx)⟩

end SSA.Veacde6ef.SC.Pool
