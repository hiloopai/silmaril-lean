module

public import Silmaril.Proofs.SSA.KrishnaswamiPermRuns.Thread.EffRSmul.Conjugation

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/EffRSmul.lean
   Revision 26b65f27bbb41acd9277548fd81c824699bcaaa2. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

namespace Proofs.EffRSmul

/-! ## Starts and stop posts -/

section Start

variable {π : FinPerm 𝔸} {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D D₁ : Finset 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml}

theorem one_conj (π : FinPerm 𝔸) (T : Tbl 𝔸 W Fml) (t : 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) (o : Option Fml) :
    π⁻¹ • (Cfg.one T t (π • c) (π • p) o : Cfg 𝔸 S W Fml X) =
      Cfg.one (π⁻¹ • T) (π⁻¹ t) c p (π⁻¹ • o) := by
  rw [Cfg.smul_one, inv_smul_smul, inv_smul_smul]

theorem one_unconj (π : FinPerm 𝔸) (T : Tbl 𝔸 W Fml) (t : 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) (o : Option Fml) :
    π • (Cfg.one (π⁻¹ • T) (π⁻¹ t) c p (π⁻¹ • o) : Cfg 𝔸 S W Fml X) =
      Cfg.one T t (π • c) (π • p) o := by
  rw [Cfg.smul_one, smul_inv_smul, smul_inv_smul, FinPerm.apply_inv_self]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem StopOk.conj
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hSp : ∀ D r, r ∈ Sp D → π • r ∈ Sp' (D.map π.toEmbedding)) (h : StopOk sem Sp' o) :
    StopOk sem Sp (π⁻¹ • o) := by
  cases o with
  | some Q =>
    show ∀ D, Sp D ⊆ sem (π⁻¹ • Q)
    intro D r hr
    have h1 := hsem π⁻¹ _ _ (h _ (hSp D r hr))
    rwa [inv_smul_smul] at h1
  | none =>
    show ∀ D, Sp D = ∅
    intro D
    refine Set.eq_empty_iff_forall_notMem.2 fun r hr => ?_
    have h1 := hSp D r hr
    rw [h _] at h1
    exact h1

theorem start_conj
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hSp : ∀ D r, r ∈ Sp D → π • r ∈ Sp' (D.map π.toEmbedding))
    {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {q : E.Q}
    (hD : D.map π.toEmbedding ⊆ D₁) (hK : Start E D₁ T t (π • p) o q) (hS : StopOk sem Sp' o)
    (hF : Fits sem (Cfg.one T t (π • c) (π • p) o) (E.part q)) :
    D ⊆ D₁.map π⁻¹.toEmbedding ∧
      Start (E.conj π) (D₁.map π⁻¹.toEmbedding) (π⁻¹ • T) (π⁻¹ t) p (π⁻¹ • o) ⟨q⟩ ∧
      StopOk sem Sp (π⁻¹ • o) ∧
      Fits sem (Cfg.one (π⁻¹ • T) (π⁻¹ t) c p (π⁻¹ • o)) ((E.conj π).part ⟨q⟩) := by
  refine ⟨fun a ha => ?_, ?_, StopOk.conj hsem hSp hS, ?_⟩
  · rw [FinPerm.mem_map, inv_inv]
    exact hD (by rw [FinPerm.mem_map, FinPerm.inv_apply_self]; exact ha)
  · have h1 := Start.conj hK π
    rwa [inv_smul_smul] at h1
  · have h1 := hF.smul hsem π⁻¹
    rwa [one_conj] at h1

end Start

/-! ## Validity and order -/

theorem LFault.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} (h : LFault M sem D σ) :
    LFault M sem (D.map π.toEmbedding) (π • σ) := by
  obtain ⟨t, c, p, ht, hf⟩ := h
  refine ⟨π t, π • c, π • p, FMap.smul_val_of_some π ht, ?_⟩
  have h1 := hf.smul hE hsem π
  rwa [Cfg.smul_tok_val] at h1

variable {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem ValidRuns.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {Post Post' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    (hPost : ∀ D y, y ∈ Post D → π • y ∈ Post' (D.map π.toEmbedding))
    (hSp : ∀ D r, r ∈ Sp D → π • r ∈ Sp' (D.map π.toEmbedding))
    (h : ValidRuns M sem Post Sp D c p) :
    ValidRuns M sem Post' Sp' (D.map π.toEmbedding) (π • c) (π • p) := by
  refine ⟨supports_map_smul π h.sup, fun E _ D₁ q t T o hD hK hS hF D' σ' q' hr => ?_⟩
  obtain ⟨hD', hK', hS', hF'⟩ := start_conj hsem hSp hD hK hS hF
  have hr' := reach_conj hE hsem (π := π) hr
  rw [one_conj] at hr'
  have hok := h.runs (E.conj π) _ ⟨q⟩ _ _ _ hD' hK' hS' hF' _ _ _ hr'
  refine ⟨fun hf => hok.nofault (LFault.smul hE hsem π⁻¹ hf), fun s x r ho => ?_, fun κ r ht => ?_⟩
  · have ho' : (π⁻¹ • σ').out.val (π⁻¹ s) = some (π⁻¹ • x, π⁻¹ • r) :=
      FMap.smul_val_of_some π⁻¹ ho
    obtain ⟨e, hm⟩ := hok.out _ _ _ ho'
    refine ⟨π⁻¹.injective e, ?_⟩
    have h1 := hPost _ _ hm
    rw [FinPerm.map_inv_map] at h1
    have e2 : π • ((π⁻¹ • x, π⁻¹ • r) : X × Part 𝔸 W Fml) = (x, r) :=
      smul_inv_smul π ((x, r) : X × Part 𝔸 W Fml)
    rwa [e2] at h1
  · have ht' := Cfg.pool_smul_node π⁻¹ ht
    have h1 := hSp _ _ (hok.stop _ _ ht')
    rwa [FinPerm.map_inv_map, smul_inv_smul] at h1

theorem ShowsLeS.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (hSp : ∀ D r, r ∈ Sp D → π • r ∈ Sp' (D.map π.toEmbedding))
    (h : ShowsLeS M sem Sp D c c' p) :
    ShowsLeS M sem Sp' (D.map π.toEmbedding) (π • c) (π • c') (π • p) where
  ends E _ D₁ q t T o hD hK hS hF σ' q' he := by
    obtain ⟨hD', hK', hS', hF'⟩ := start_conj hsem hSp hD hK hS hF
    have h1 := Ends.conj hE hsem (π := π) he
    rw [one_conj] at h1
    have h2 := Ends.unconj hE hsem (h.ends (E.conj π) _ ⟨q⟩ _ _ _ hD' hK' hS' hF' _ _ h1)
    rwa [one_unconj, FinPerm.map_inv_map, smul_inv_smul] at h2
  covers E _ D₁ q t T o hD hK hS hF q' he := by
    obtain ⟨hD', hK', hS', hF'⟩ := start_conj hsem hSp hD hK hS hF
    have h1 := Covers.conj hE hsem (π := π) he
    rw [one_conj] at h1
    have h2 := Covers.unconj hE hsem (h.covers (E.conj π) _ ⟨q⟩ _ _ _ hD' hK' hS' hF' _ h1)
    rwa [one_unconj, FinPerm.map_inv_map] at h2
  divAt E _ D₁ q t T o hD hK hS hF q' he := by
    obtain ⟨hD', hK', hS', hF'⟩ := start_conj hsem hSp hD hK hS hF
    have h1 := DivAt.conj hE hsem (π := π) he
    rw [one_conj] at h1
    have h2 := DivAt.unconj hE hsem (h.divAt (E.conj π) _ ⟨q⟩ _ _ _ hD' hK' hS' hF' _ h1)
    rwa [one_unconj, FinPerm.map_inv_map] at h2
  infs E _ D₁ q t T o hD hK hS hF he := by
    obtain ⟨hD', hK', hS', hF'⟩ := start_conj hsem hSp hD hK hS hF
    have h1 := Infs.conj hE hsem (π := π) he
    rw [one_conj] at h1
    have h2 := Infs.unconj hE hsem (h.infs (E.conj π) _ ⟨q⟩ _ _ _ hD' hK' hS' hF' h1)
    rwa [one_unconj, FinPerm.map_inv_map] at h2

theorem ShowsStuckS.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (hSp : ∀ D r, r ∈ Sp D → π • r ∈ Sp' (D.map π.toEmbedding))
    (h : ShowsStuckS M sem Sp D c c' p) :
    ShowsStuckS M sem Sp' (D.map π.toEmbedding) (π • c) (π • c') (π • p) := by
  intro E _ D₁ q t T o hD hK hS hF q' he
  obtain ⟨hD', hK', hS', hF'⟩ := start_conj hsem hSp hD hK hS hF
  have h1 := StuckAt.conj hE hsem (π := π) he
  rw [one_conj] at h1
  have h2 := StuckAt.unconj hE hsem (h (E.conj π) _ ⟨q⟩ _ _ _ hD' hK' hS' hF' _ h1)
  rwa [one_unconj, FinPerm.map_inv_map] at h2

theorem LeR.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (hSp : ∀ D r, r ∈ Sp D → π • r ∈ Sp' (D.map π.toEmbedding))
    (h : LeR M sem Sp D c c' p) :
    LeR M sem Sp' (D.map π.toEmbedding) (π • c) (π • c') (π • p) :=
  ⟨ValidRuns.smul hE hsem π (fun _ _ _ => trivial) hSp h.valid,
    ValidRuns.smul hE hsem π (fun _ _ _ => trivial) hSp h.valid',
    ShowsLeS.smul hE hsem π hSp h.shows, ShowsStuckS.smul hE hsem π hSp h.stuck⟩

theorem LeRet.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (h : LeRet M sem D c c' p) :
    LeRet M sem (D.map π.toEmbedding) (π • c) (π • c') (π • p) :=
  LeR.smul (Sp := fun _ => ∅) hE hsem π (fun _ _ hr => hr.elim) h

theorem EquivR.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (hSp : ∀ D r, r ∈ Sp D → π • r ∈ Sp' (D.map π.toEmbedding))
    (h : EquivR M sem Sp D c c' p) :
    EquivR M sem Sp' (D.map π.toEmbedding) (π • c) (π • c') (π • p) :=
  ⟨LeR.smul hE hsem π hSp h.1, LeR.smul hE hsem π hSp h.2⟩

theorem EquivRet.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (h : EquivRet M sem D c c' p) :
    EquivRet M sem (D.map π.toEmbedding) (π • c) (π • c') (π • p) :=
  ⟨LeRet.smul hE hsem π h.1, LeRet.smul hE hsem π h.2⟩

theorem LeRet.smul_of_fixes (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {π : FinPerm 𝔸} (hπ : ∀ a ∈ D, π a = a) (h : LeRet M sem D c c' p) :
    LeRet M sem D (π • c) (π • c') (π • p) := by
  have h1 := LeRet.smul hE hsem π h
  rwa [FinPerm.map_eq_of_fixes hπ] at h1

theorem EquivRet.smul_of_fixes (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {π : FinPerm 𝔸} (hπ : ∀ a ∈ D, π a = a) (h : EquivRet M sem D c c' p) :
    EquivRet M sem D (π • c) (π • c') (π • p) :=
  ⟨LeRet.smul_of_fixes hE hsem hπ h.1, LeRet.smul_of_fixes hE hsem hπ h.2⟩

/-! ## Effect predicates -/

theorem RoR.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (h : RoR M sem D c p) : RoR M sem (D.map π.toEmbedding) (π • c) (π • p) := by
  rcases h with ⟨e, he⟩ | h0
  · have h1 := LeRet.smul hE hsem π he
    rw [Tree.smul_ret] at h1
    exact Or.inl ⟨π • e, h1⟩
  · have h1 := LeRet.smul hE hsem π h0
    rw [Tree.smul_bot] at h1
    exact Or.inr h1

theorem DetR.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (h : DetR M sem D c p) :
    DetR M sem (D.map π.toEmbedding) (π • c) (π • p) := by
  obtain ⟨s, c₀, hs, hdet, hle⟩ := h
  refine ⟨s.map π.toEmbedding, π • c₀, ?_, ?_, ?_⟩
  · rw [← Finset.map_union]
    exact supports_map_smul π hs
  · exact Machine.psiDet_smul (D := ∅) hE π hdet
  · have h1 := LeRet.smul hE hsem π hle
    rwa [Tree.smul_thrF, Finset.map_union] at h1

theorem NbR.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (hSp : ∀ D r, r ∈ Sp D → π • r ∈ Sp' (D.map π.toEmbedding))
    (h : NbR M sem Sp D c p) : NbR M sem Sp' (D.map π.toEmbedding) (π • c) (π • p) := by
  have h1 := ShowsStuckS.smul hE hsem π hSp h
  rwa [Tree.smul_bot] at h1

theorem UnitR.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {ϖ : Pred} (h : UnitR M sem ϖ D c p) :
    UnitR M sem ϖ (D.map π.toEmbedding) (π • c) (π • p) := by
  cases ϖ
  · exact RoR.smul hE hsem π h
  · exact DetR.smul hE hsem π h
  · exact NbR.smul (Sp := fun _ => ∅) hE hsem π (fun _ _ hr => hr.elim) h

end Proofs.EffRSmul

end SSA.Pool
