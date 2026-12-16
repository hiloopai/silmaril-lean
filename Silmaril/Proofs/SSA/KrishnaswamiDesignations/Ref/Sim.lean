module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.Sim.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Ref.Beta.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/Sim.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise

namespace Ref

-- `I♭` is the interpretation of a model `I` with a machine (`I.toInterpretation`).
local postfix:max "♭" => Model.toInterpretation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {Γ : Ctx S} {l k k' k'' : S.LTy}

theorem RTm.proof_den_sim_left (t : RTm I♭ Γ (.prod k k') (.lab k')) (h : RTm I♭ Γ k'' (.lab k'))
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

theorem AgreeLab.proof_fixSim {m₁ m₂ : Mode} {φ φ' φh : Fx} {K : LTyR I♭ Γ k} {M : LTyR I♭ Γ k'}
    {M' : LTyR I♭ Γ k''} {s : RTm I♭ Γ l (.lab k)} {t : RTm I♭ Γ (.prod k k') (.lab k')}
    {t' : RTm I♭ Γ (.prod k k'') (.lab k'')} {h : RTm I♭ Γ k'' (.lab k')}
    (ht : ValidLab m₁ ((LTyR.prod K M).set Fx.one) t (M.set φ))
    (ht' : ValidLab m₂ ((LTyR.prod K M').set Fx.one) t' (M'.set φ'))
    (hh : ValidLab .tot (M'.set Fx.one) h (M.set φh)) (hside : φh.det ∨ (φ.det ∧ φ'.nb))
    (hsim : AgreeLab (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) :
    AgreeLab (.fix s t) (h.ssubst (.fix s t')) M := fun γ e => by
  -- at exits with the effect `1`, the typings are those of theory 6.1
  have ht := validLab_one_iff.1 ht
  have ht' := validLab_one_iff.1 ht'
  have hh := validLab_one_iff.1 hh
  have hM := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have hN := Machine.withGhost_noInvent (El := TyDen I.base) hI hW1
  have hQI : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (sumPost (K.post γ) (M.post γ)) := by
    rw [← LTyR.post_prod]
    exact (LTyR.prod K M).supports_post γ
  have hQJ : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (sumPost (K.post γ) (M'.post γ)) := by
    rw [← LTyR.post_prod]
    exact (LTyR.prod K M').supports_post γ
  have hc : ∀ x, I.M.Triple (t.den γ x) {h | (x, h) ∈ M.post γ}
      (sumPost (K.post γ) (M.post γ)) := fun x => by
    have := (ht γ x).triple
    rwa [LTyR.post_prod] at this
  have hd : ∀ z, I.M.Triple (t'.den γ z) {h | (z, h) ∈ M'.post γ}
      (sumPost (K.post γ) (M'.post γ)) := fun z => by
    have := (ht' γ z).triple
    rwa [LTyR.post_prod] at this
  have hm : ∀ x, I.M.TripleTotal (h.den γ x) {h | (x, h) ∈ M.post γ} (M'.post γ) :=
    fun x => (hh γ x).1
  have hmd : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸)
      (fun x => Tree.bind (h.den γ x) (Tree.dagger (t'.den γ))) := by
    have := FunSupports.bind (h.funSupports_den γ) (FunSupports.dagger (t'.funSupports_den γ))
    rwa [Set.union_self] at this
  have e0 : (h.ssubst (.fix s t')).den γ e =
      Tree.bind (Tree.bind (h.den γ e) (Tree.dagger (t'.den γ))) (s.den γ) := by
    rw [RTm.den_ssubst]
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
        rw [RTm.proof_den_sim_left, RTm.den_ssubst] at this
        exact this }
  refine H.out_eq (supm (K.supports_post γ)) ?_ Finset.subset_union_right hh₀ hj
  rcases hside with hdet | ⟨hdet, hnb⟩
  · exact H.stepT_fun fun x w ⟨h₁, hj₁, hm₁⟩ => (hh γ x).2.2.1 hdet h₁ hm₁ g w hj₁
  · exact H.stepT_det (fun x w ⟨h₁, hj₁, hm₁⟩ => (ht γ x).2.2.1 hdet h₁ hm₁ g w hj₁)
      fun z v ⟨h₁, hj₁, hm₁⟩ => ((ht' γ z).2.2.2 hnb h₁ hm₁ g v hj₁).2.1

end

end Ref

end SSA.Designated
