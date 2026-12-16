module

public import Silmaril.SSA.StrongIndexed.Realization.Defs

public section

namespace Silmaril.SSA.StrongIndexed.Proofs

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.SSA (Model Distributive StrongMonad)

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
variable {M : Model V} {T : StrongMonad V} (H : Actions M T) {P Q : Computation M}

private theorem evaluate_unit (f : P ⟶ Q) : evaluate M f = (λ_ _).hom ≫ post M f := by
  rw [leftUnitor_hom, comp_post, evaluate, toUnit_unique (fst _ _) (toUnit _)]

theorem post_linear (f : P ⟶ Q) : T.map (post M f) ≫ H.act Q = H.act P ≫ post M f := by
  have h := H.linear f
  rw [evaluate_unit, Functor.map_comp, Category.assoc, ← Category.assoc (T.str ..),
    T.str_leftUnitor, leftUnitor_naturality_assoc] at h
  exact (cancel_epi (λ_ _).hom).mp h.symm

theorem comparison_f (A : V) :
    (comparison H A).f = T.map (M.inn A M.I) ≫ H.act (freeObj M A) := by
  unfold comparison Monad.adj
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  rfl

theorem comparison_unit (A : V) : T.unit A ≫ (comparison H A).f = M.inn A M.I := by
  erw [comparison_f, T.unit_map_assoc, H.unit, Category.comp_id]

private theorem generators (A : V) (f : freeObj M A ⟶ Q) :
    M.inn A M.I ≫ post M f = transpose M A Q f :=
  comp_post M _ f

private theorem generated_ext (h : HasFree H) {A : V} {f g : H.alg (freeObj M A) ⟶ H.alg Q}
    (eq : M.inn A M.I ≫ f.f = M.inn A M.I ≫ g.f) : f = g := by
  obtain ⟨p, hp⟩ := h.full f
  obtain ⟨q, hq⟩ := h.full g
  erw [← hp, ← hq, generators, generators] at eq
  have : p = q := (transpose M A Q).injective eq
  exact Monad.Algebra.Hom.ext (hp.symm.trans (this ▸ hq))

theorem comparison_iso (h : HasFree H) (A : V) : IsIso (comparison H A) := by
  obtain ⟨P, ⟨i⟩⟩ := h.contains A
  let f := (transpose M A P).symm (T.unit A ≫ i.inv.f)
  let g : H.alg (freeObj M A) ⟶ H.alg P := ⟨post M f, post_linear H f⟩
  have gen : M.inn A M.I ≫ g.f = T.unit A ≫ i.inv.f :=
    (generators A f).trans ((transpose M A P).apply_symm_apply _)
  let back := g ≫ i.hom
  have cancel : i.inv.f ≫ i.hom.f = 𝟙 _ := congrArg Monad.Algebra.Hom.f i.inv_hom_id
  have hb : M.inn A M.I ≫ back.f = T.unit A := by
    change M.inn A M.I ≫ g.f ≫ i.hom.f = _
    erw [← Category.assoc, gen, Category.assoc, cancel, Category.comp_id]
  refine ⟨⟨back, ?_, ?_⟩⟩
  · apply (T.toMonad.adj.homEquiv ..).injective
    unfold Monad.adj
    rw [Adjunction.mkOfHomEquiv_homEquiv]
    change T.unit A ≫ (comparison H A).f ≫ back.f = T.unit A ≫ 𝟙 _
    erw [← Category.assoc, comparison_unit, hb, Category.comp_id]
  · apply generated_ext H h
    change M.inn A M.I ≫ back.f ≫ (comparison H A).f = M.inn A M.I ≫ 𝟙 _
    erw [← Category.assoc, hb, comparison_unit, Category.comp_id]

variable {Δ A B : V}

private theorem evaluate_lift (f : Δ ⟶ M.hom M.I P) (w : Δ ⟶ M.hom P Q) :
    lift (𝟙 Δ) f ≫ evaluate M w = M.comp f w := by
  rw [evaluate, M.reidx_comp, lift_snd, lift_fst_assoc, Category.id_comp]

private theorem evaluate_inn (g : Δ ⊗ A ⟶ M.hom M.I Q) :
    Δ ◁ M.inn A M.I ≫ evaluate M (M.cocur g) = g := by
  rw [evaluate, M.reidx_comp, whiskerLeft_snd, whiskerLeft_fst_assoc, M.inn_cocur]

-- This identity uses contextual linearity and does not require fullness.
theorem comparison_bind (f : Δ ⟶ T.obj A) (g : Δ ⊗ A ⟶ T.obj B) :
    M.Kd.bind (f ≫ (comparison H A).f) (g ≫ (comparison H B).f) =
      T.bind f g ≫ (comparison H B).f := by
  change M.comp _ (M.cocur _) = _
  erw [← evaluate_lift, comparison_f H A, ← lift_whiskerLeft, Category.assoc,
    whiskerLeft_comp_assoc, H.linear, T.whiskerLeft_map_str_assoc, ← Functor.map_comp_assoc,
    evaluate_inn, Functor.map_comp_assoc]
  have hb : T.map (comparison H B).f ≫ H.act (freeObj M B) =
      T.μ.app B ≫ (comparison H B).f := (comparison H B).h
  erw [hb, StrongMonad.bind, StrongMonad.ext]
  simp only [Category.assoc]

end Silmaril.SSA.StrongIndexed.Proofs
