module

public import Silmaril.SSA.KrishnaswamiEffectGen.Thread.EffRLoop.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.EffOrderGen.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EffOrderFix.lean
   Revision 4b3f8f5b7262073b5b7288ca9a6c4dc4423496b1. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V4b3f8f5b.SC

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ}

variable {l k k' : S.LTy} {L : LTyR T.parts Γ l}

theorem CEffLabR.proof_fix (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ k'}
    {s : CTm T Γ ξ l (.lab k)} {t : CTm T Γ ξ (.prod k k') (.lab k')} (hs : CEffLabR L s K)
    (ht : CEffLabR (.prod K M) t M) (hR : (scRuns T).ValidLab (.prod K M) t M) :
    CEffLabR L (.fix s t) M := fun π γ e hπ q hq D hD hqD => by
  have hsub : supp γ ⊆ D := Finset.subset_union_left.trans hD
  have he : Supports (↑D : Set 𝔸) (Tree.ret e : T.Tr (I.lab k')) :=
    Machine.supports_ret_of_supp (Finset.subset_union_right.trans hD)
  obtain ⟨O₀, hO₀⟩ := q.2.exists_set
  have hM := Model.mt_persAct hL hW1
  have hEm := Model.mt_equivariant (I := I) hE
  have hIm := Model.mt_noInvent hI hW1
  let J : Finset 𝔸 → Set (I.lab k' × Part 𝔸 W T.Fml) := fun D' =>
    {y | (M.fx y.1).has π ∧ (∃ O, ((y.2, q.2.set O) : LPart 𝔸 W T.Fml) ∈ M.at γ y.1) ∧ supp y.2 ⊆ D'}
  let PostK : Finset 𝔸 → Set (I.lab k × Part 𝔸 W T.Fml) := fun D' =>
    {y | (K.fx y.1).has π ∧ y ∈ postP (K.at γ) q.2 ∧ supp y.2 ⊆ D'}
  have hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂ := fun _ _ h y hy => ⟨hy.1, hy.2.1, hy.2.2.trans h⟩
  have hPostK : ∀ D₁ D₂, D₁ ⊆ D₂ → PostK D₁ ⊆ PostK D₂ :=
    fun _ _ h y hy => ⟨hy.1, hy.2.1, hy.2.2.trans h⟩
  have hmJ : (e, q.1) ∈ J D := ⟨hπ, ⟨O₀, by rw [hO₀]; exact hq⟩, hqD⟩
  have hbody : ∀ (D' : Finset 𝔸) (a : I.lab k') (p : Part 𝔸 W T.Fml), supp γ ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret a : T.Tr (I.lab k')) → (a, p) ∈ J D' →
      _root_.SSA.Pool.ValidRuns I.Mt T.sem (fun D => sumPost (PostK D) (J D)) (fun _ => ∅) D'
        (t.den γ a) p := by
    intro D' a p hsD ha hm
    obtain ⟨hπa, ⟨O, hO⟩, hp⟩ := hm
    have hDa : supp γ ∪ supp a ⊆ D' :=
      Finset.union_subset hsD (Machine.supported_ret_subset ha)
    have h1 := (ht π γ a hπa (p, q.2.set O) hO D' hDa hp).1
    have h2 := scRuns_validLab.1 hR γ a (p, q.2.set O) hO D' hDa hp
    refine _root_.SSA.Pool.ValidRuns.conseq (_root_.SSA.Pool.ValidRuns.names hW1 (_root_.SSA.Pool.ValidRuns.inter h1 h2))
      (fun D'' y hy => ?_) fun _ => subset_rfl
    obtain ⟨⟨hπy, O', hO'⟩, hyD⟩ := hy
    obtain ⟨z, p'⟩ := y
    rw [Obs.set_set] at hO'
    cases z with
    | inl b => exact ⟨hπy, ⟨O', hO'⟩, hyD⟩
    | inr a' => exact ⟨hπy, ⟨O', hO'⟩, hyD⟩
  have hbodyU : ∀ (D' : Finset 𝔸) (a : I.lab k') (p : Part 𝔸 W T.Fml), supp γ ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret a : T.Tr (I.lab k')) → (a, p) ∈ J D' →
      _root_.SSA.Pool.ValidRuns I.Mt T.sem
        (fun D => sumPost (Set.univ : Set (I.lab k × Part 𝔸 W T.Fml)) (J D)) (fun _ => ∅) D'
        (t.den γ a) p := fun D' a p hsD ha hm =>
    _root_.SSA.Pool.ValidRuns.conseq (hbody D' a p hsD ha hm) (fun D'' y hy => by
      obtain ⟨z, p'⟩ := y
      cases z with
      | inl b => exact trivial
      | inr a' => exact hy) fun _ => subset_rfl
  have hloop : _root_.SSA.Pool.ValidRuns I.Mt T.sem PostK (fun _ => ∅) D (Tree.dagger (t.den γ) e) q.1 :=
    _root_.SSA.Pool.ValidRuns.dagger hW1 hM hEm hIm T.sem_smul hPostK (t.funSupports_den γ) hbody hsub he
      hmJ
  have hx : ExitsAt π K D (Tree.dagger (t.den γ) e) q :=
    _root_.SSA.Pool.ValidRuns.conseq hloop (fun _ y hy => hy.1) fun _ => subset_rfl
  have hRK : _root_.SSA.Pool.ValidRuns I.Mt T.sem (fun _ => postP (K.at γ) q.2) (fun _ => ∅) D
      (Tree.dagger (t.den γ) e) q.1 :=
    _root_.SSA.Pool.ValidRuns.conseq hloop (fun _ y hy => hy.2.1) fun _ => subset_rfl
  have hu : Pool.UnitR I.Mt T.sem π D (Tree.dagger (t.den γ) e) q.1 := by
    have hbodyE : ∀ (D' : Finset 𝔸) (a : I.lab k') (p : Part 𝔸 W T.Fml), supp γ ⊆ D' →
        Supports (↑D' : Set 𝔸) (Tree.ret a : T.Tr (I.lab k')) → (a, p) ∈ J D' →
        Pool.UnitR I.Mt T.sem π D' (t.den γ a) p := by
      intro D' a p hsD ha hm
      obtain ⟨hπa, ⟨O, hO⟩, hp⟩ := hm
      exact (ht π γ a hπa (p, q.2.set O) hO D'
        (Finset.union_subset hsD (Machine.supported_ret_subset ha)) hp).2
    cases π with
    | ro =>
      refine _root_.SSA.Pool.RoR.dagger hW1 hM hEm hIm T.sem_smul (t.funSupports_den γ) hsub
        (Inv := fun a => (M.fx a).has .ro ∧
          ∃ O, ((q.1, q.2.set O) : LPart 𝔸 W T.Fml) ∈ M.at γ a)
        (fun a ha hm => ?_) (fun hst a ha hm a' hle => ?_)
        (Finset.subset_union_right.trans hD) ⟨hπ, O₀, by rw [hO₀]; exact hq⟩
      · exact hbodyE D a q.1 hsub (Machine.supports_ret_of_supp ha) ⟨hm.1, hm.2, hqD⟩
      · obtain ⟨D', -, hm'⟩ := _root_.SSA.Pool.LeRet.mem_post hst hle
          (hbody D a q.1 hsub (Machine.supports_ret_of_supp ha) ⟨hm.1, hm.2, hqD⟩)
        exact ⟨hm'.1, hm'.2.1⟩
    | det =>
      exact Pool.DetR.dagger hJ (t.funSupports_den γ) hbodyU hbodyE hsub he hmJ
        (_root_.SSA.Pool.ValidRuns.conseq hloop (fun _ => Set.subset_univ _) fun _ => subset_rfl)
    | nb =>
      exact _root_.SSA.Pool.NbR.dagger hW1 hM hEm hIm T.sem_smul hJ (t.funSupports_den γ) hbodyU hbodyE
        hsub he hmJ
  exact EffAtR.bindS hE hI hW1 hL (s.funSupports_den γ) hsub hqD ⟨hx, hu⟩ hRK
    fun x hx q' hq' D' hD' hqD' => hs π γ x hx q' hq' D' hD' hqD'

theorem CEffLabR.proof_fixTotal (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    {O : S.Ty} {K : LTyR T.parts Γ k} {M : LTyR T.parts (O :: Γ) k'}
    {s : CTm T Γ ξ l (.lab k)} {t : CTm T Γ ξ (.prod k k') (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) (hs : CEffLabR L s K)
    (ht : CEffLabR (.prod K.wk (M.lower ρ hρ)) t.wkG M)
    (hR : (scRuns T).ValidLab (.prod K.wk (M.lower ρ hρ)) t.wkG M) :
    CEffLabR L (.fix s t) M.ex := by
  have hfx : ∀ e, (LTyR.prod (K.wk (A := O)) (M.lower ρ hρ)).fx e =
      ((LTyR.prod K M.ex).wk (A := O)).fx e := by
    intro e
    rw [LTyR.fx_wk, LTyR.fx_prod, LTyR.fx_prod, LTyR.fx_wk, LTyR.fx_lower, LTyR.fx_ex]
  have ht' : CEffLabR ((LTyR.prod K M.ex).wk (A := O)) t.wkG M := fun π γ e hπ q hq D hD hqD => by
    have h := ht π γ e hπ q hq D hD hqD
    refine ⟨_root_.SSA.Pool.ValidRuns.conseq h.1 (fun _ y hy => ?_) fun _ => subset_rfl, h.2⟩
    show (((LTyR.prod K M.ex).wk (A := O)).fx y.1).has π
    rw [← hfx]
    exact hy
  have hR' : (scRuns T).ValidLab ((LTyR.prod K M.ex).wk (A := O)) t.wkG M := by
    refine SafeRel.ValidLab.narrow scRuns_cons hR fun γ e w hw => ?_
    obtain ⟨γ₀, n⟩ := γ
    rw [LTyR.at_wk]
    cases e with
    | inl b =>
      have h1 : w ∈ (K.wk (A := O)).at (γ₀, n) b := hw
      rw [LTyR.at_wk] at h1
      exact h1
    | inr a =>
      have h1 : w ∈ (M.lower ρ hρ).at (γ₀, n) a := hw
      rw [LTyR.at_lower] at h1
      obtain ⟨m, -, hm⟩ := h1
      show w ∈ M.ex.at γ₀ a
      rw [LTyR.at_ex]
      exact ⟨m, hm⟩
  exact CEffLabR.proof_fix hE hI hW1 hL hs (CEffLabR.ex hE hW1 ht')
    (SafeRel.ValidLab.ex (scRuns_forget hE hW1) scRuns_knMono hR')

end SSA.V4b3f8f5b.SC
