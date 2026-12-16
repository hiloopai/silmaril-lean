module

public import Silmaril.SSA.Krishnaswami.Ref.Sim.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.Beta.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Sim.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S} {l k k' k'' : S.LTy}

theorem RTmD16.proof_den_sim_left (t : RTmD16 I Γ (.prod k k') (.lab k')) (h : RTmD16 I Γ k'' (.lab k'))
    (γ : I.env Γ) :
    (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))).den γ =
      fun x => Tree.bind (t.den γ x) (Machine.hat (h.den γ)) := by
  rw [den_ssubst]
  funext x
  show Tree.bind (t.den γ x) _ = _
  congr 1
  funext z
  cases z with
  | inl y => rfl
  | inr x' =>
    show (h.ssubst (.snd .stoup)).den γ x' = _
    rw [den_ssubst]
    rfl

section

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

theorem AgreeLabD16.proof_fixSim {m₁ m₂ : Mode} {φ φ' φh : Fx} {K : LTyRD16 I Γ k} {M : LTyRD16 I Γ k'}
    {M' : LTyRD16 I Γ k''} {s : RTmD16 I Γ l (.lab k)} {t : RTmD16 I Γ (.prod k k') (.lab k')}
    {t' : RTmD16 I Γ (.prod k k'') (.lab k'')} {h : RTmD16 I Γ k'' (.lab k')}
    (ht : ValidLabD16 m₁ ((LTyRD16.prod K M).set Fx.one) t (M.set φ))
    (ht' : ValidLabD16 m₂ ((LTyRD16.prod K M').set Fx.one) t' (M'.set φ'))
    (hh : ValidLabD16 .tot (M'.set Fx.one) h (M.set φh)) (hside : φh.det ∨ (φ.det ∧ φ'.nb))
    (hsim : AgreeLabD16 (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) :
    AgreeLabD16 (.fix s t) (h.ssubst (.fix s t')) M := fun γ e => by
  -- at exits with the effect `1`, the typings are those of theory 6.1
  have ht := validLab_one_iffD16.1 ht
  have ht' := validLab_one_iffD16.1 ht'
  have hh := validLab_one_iffD16.1 hh
  have hM := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have hN := Machine.withGhost_noInvent (El := TyDen I.base) hI hW1
  have hQI : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (sumPost (K.post γ) (M.post γ)) := by
    rw [← LTyRD16.post_prod]
    exact (LTyRD16.prod K M).supports_post γ
  have hQJ : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (sumPost (K.post γ) (M'.post γ)) := by
    rw [← LTyRD16.post_prod]
    exact (LTyRD16.prod K M').supports_post γ
  have hc : ∀ x, I.M.Triple (t.den γ x) {h | (x, h) ∈ M.post γ}
      (sumPost (K.post γ) (M.post γ)) := fun x => by
    have := (ht γ x).triple
    rwa [LTyRD16.post_prod] at this
  have hd : ∀ z, I.M.Triple (t'.den γ z) {h | (z, h) ∈ M'.post γ}
      (sumPost (K.post γ) (M'.post γ)) := fun z => by
    have := (ht' γ z).triple
    rwa [LTyRD16.post_prod] at this
  have hm : ∀ x, I.M.TripleTotal (h.den γ x) {h | (x, h) ∈ M.post γ} (M'.post γ) :=
    fun x => (hh γ x).1
  have hmd : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸)
      (fun x => Tree.bind (h.den γ x) (Tree.dagger (t'.den γ))) := by
    have := FunSupports.bind (h.funSupports_den γ) (FunSupports.dagger (t'.funSupports_den γ))
    rwa [Set.union_self] at this
  have e0 : (h.ssubst (.fix s t')).den γ e =
      Tree.bind (Tree.bind (h.den γ e) (Tree.dagger (t'.den γ))) (s.den γ) := by
    rw [RTmD16.den_ssubst]
    show Tree.bind (h.den γ e) (fun z => Tree.bind (Tree.dagger (t'.den γ) z) (s.den γ)) = _
    rw [Tree.bind_assoc]
  show I.M.Agree (Tree.bind (Tree.dagger (t.den γ) e) (s.den γ)) _ (M.at γ e)
  rw [e0]
  refine Machine.Agree.bind hM hN ((FunSupports.dagger (t.funSupports_den γ)).apply e)
    (hmd.apply e) (s.funSupports_den γ) (s.funSupports_den γ) (K.supports_post γ)
    (Machine.Triple.dagger hM (t.funSupports_den γ) (K.supports_post γ) hQI hc e) ?_
    fun x => Machine.Agree.refl _ _
  intro h₀ hh₀ g w hj
  let D : Finset 𝔸 := supp γ ∪ supp g ∪ supp e
  have hγD : (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) ⊆ ↑D := Finset.coe_subset.2
    (Finset.subset_union_left.trans Finset.subset_union_left)
  have supm : ∀ {α : Type} [MulAction (FinPerm 𝔸) α] {x : α},
      Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) x → Supports (↑D : Set 𝔸) x :=
    fun hx π hπ => hx π fun a ha => hπ a (hγD ha)
  have H : I.M.SimHyp (t.den γ) (t'.den γ) (h.den γ) (K.post γ) (M.post γ) (M'.post γ) g D :=
    { hE := hM
      hI := hN
      cs := (t.funSupports_den γ).mono hγD
      ds := (t'.funSupports_den γ).mono hγD
      ms := (h.funSupports_den γ).mono hγD
      gs := Finset.subset_union_right.trans Finset.subset_union_left
      QI := supm hQI
      QJ := supm hQJ
      Is := supm (M.supports_post γ)
      Js := supm (M'.supports_post γ)
      hc := hc
      hd := hd
      hm := hm
      sim := fun x => by
        have := hsim γ x
        rw [RTmD16.proof_den_sim_left, RTmD16.den_ssubst] at this
        exact this }
  refine H.out_eq (supm (K.supports_post γ)) ?_ Finset.subset_union_right hh₀ hj
  rcases hside with hdet | ⟨hdet, hnb⟩
  · exact H.stepT_fun fun x w ⟨h₁, hj₁, hm₁⟩ => (hh γ x).2.2.1 hdet h₁ hm₁ g w hj₁
  · exact H.stepT_det (fun x w ⟨h₁, hj₁, hm₁⟩ => (ht γ x).2.2.1 hdet h₁ hm₁ g w hj₁)
      fun z v ⟨h₁, hj₁, hm₁⟩ => ((ht' γ z).2.2.2 hnb h₁ hm₁ g v hj₁).2.1

end

end Ref

end SSA
