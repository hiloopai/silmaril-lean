module

public import Silmaril.SSA.Krishnaswami.Cat.Model.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Cat/ModelProd.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Products of models of EEC† (used for proofs.md §8.10)

The Kleisli model of §8.10 has the computation category `Alg × Algᵒᵖ`.  This file provides the
general construction behind it:

* `Model.product M N`: the product of two models over the same `V`.  Objects are pairs, the object
  of maps is the product `M.hom P₁ Q₁ ⊗ N.hom P₂ Q₂`, and every connective is componentwise.
  `I` and `R` are the pairs of those of `M` and `N`.
* `Model.dual_product`: the dual of a product is the product of the duals, definitionally.
* `Model.prodKdFst`, `Model.prodKdSnd`: when `N` has exactly one computation of each type in each
  context, `K_d` of `M.product N` is isomorphic to `K_d` of `M` by the first projection; and
  symmetrically.
* `IndexedFreyd.Equiv.trans`: isomorphisms of indexed Freyd categories compose.
-/

@[expose] public section

universe w'' w' w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

/-- Isomorphisms of indexed Freyd categories compose. -/
def IndexedFreyd.Equiv.trans {K : IndexedFreyd.{w} V}
    {K' : IndexedFreyd.{w'} V} {K'' : IndexedFreyd.{w''} V} (e : K.Equiv K')
    (e' : K'.Equiv K'') : K.Equiv K'' where
  fwd f := e'.fwd (e.fwd f)
  inv f := e.inv (e'.inv f)
  inv_fwd f := by rw [e'.inv_fwd, e.inv_fwd]
  fwd_inv f := by rw [e.fwd_inv, e'.fwd_inv]
  fwd_reidx u f := by rw [e.fwd_reidx, e'.fwd_reidx]
  fwd_pure v := by rw [e.fwd_pure, e'.fwd_pure]
  fwd_bind f g := by rw [e.fwd_bind, e'.fwd_bind]
  fwd_case g₁ g₂ := by rw [e.fwd_case, e'.fwd_case]

namespace Model

-- Silmaril factors the four extensionality proofs through this equality of projections.
omit [Distributive V] in
private theorem lift_eq_lift {T X Y : V} {a a' : T ⟶ X} {b b' : T ⟶ Y} :
    lift a b = lift a' b' ↔ a = a' ∧ b = b' :=
  ⟨fun h => ⟨by simpa only [lift_fst] using congrArg (· ≫ fst X Y) h,
    by simpa only [lift_snd] using congrArg (· ≫ snd X Y) h⟩, fun ⟨ha, hb⟩ => by rw [ha, hb]⟩

/-- The product of two models: pairs of objects, pairs of maps, and every connective
componentwise. -/
def product (M N : Model V) : Model V where
  Obj := M.Obj × N.Obj
  hom P Q := M.hom P.1 Q.1 ⊗ N.hom P.2 Q.2
  id P := lift (M.id P.1) (N.id P.2)
  comp f g := lift (M.comp (f ≫ fst _ _) (g ≫ fst _ _)) (N.comp (f ≫ snd _ _) (g ≫ snd _ _))
  reidx_comp u f g := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, M.reidx_comp]
    · simp only [Category.assoc, lift_snd, N.reidx_comp]
  id_comp f := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, M.id_comp]
    · simp only [Category.assoc, lift_snd, N.id_comp]
  comp_id f := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, M.comp_id]
    · simp only [Category.assoc, lift_snd, N.comp_id]
  assoc f g h := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [lift_fst, M.assoc]
    · simp only [lift_snd, N.assoc]
  I := (M.I, N.I)
  R := (M.R, N.R)
  prod P Q := (M.prod P.1 Q.1, N.prod P.2 Q.2)
  pfst P Q := lift (M.pfst P.1 Q.1) (N.pfst P.2 Q.2)
  psnd P Q := lift (M.psnd P.1 Q.1) (N.psnd P.2 Q.2)
  pair f g := lift (M.pair (f ≫ fst _ _) (g ≫ fst _ _)) (N.pair (f ≫ snd _ _) (g ≫ snd _ _))
  pair_fst f₁ f₂ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, M.pair_fst]
    · simp only [Category.assoc, lift_snd, N.pair_fst]
  pair_snd f₁ f₂ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, M.pair_snd]
    · simp only [Category.assoc, lift_snd, N.pair_snd]
  pair_ext {Γ P Q₁ Q₂ f f'} h₁ h₂ := by
    simp only [lift_eq_lift, Category.assoc, lift_fst, lift_snd] at h₁ h₂
    exact CartesianMonoidalCategory.hom_ext _ _ (M.pair_ext h₁.1 h₂.1) (N.pair_ext h₁.2 h₂.2)
  top := (M.top, N.top)
  bang P := lift (M.bang P.1) (N.bang P.2)
  top_ext f f' := by
    apply CartesianMonoidalCategory.hom_ext
    · exact M.top_ext _ _
    · exact N.top_ext _ _
  coprod P Q := (M.coprod P.1 Q.1, N.coprod P.2 Q.2)
  cinl P Q := lift (M.cinl P.1 Q.1) (N.cinl P.2 Q.2)
  cinr P Q := lift (M.cinr P.1 Q.1) (N.cinr P.2 Q.2)
  copair f g :=
    lift (M.copair (f ≫ fst _ _) (g ≫ fst _ _)) (N.copair (f ≫ snd _ _) (g ≫ snd _ _))
  inl_copair g₁ g₂ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, M.inl_copair]
    · simp only [Category.assoc, lift_snd, N.inl_copair]
  inr_copair g₁ g₂ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, M.inr_copair]
    · simp only [Category.assoc, lift_snd, N.inr_copair]
  copair_ext {Γ P₁ P₂ Q g g'} h₁ h₂ := by
    simp only [lift_eq_lift, Category.assoc, lift_fst, lift_snd] at h₁ h₂
    exact CartesianMonoidalCategory.hom_ext _ _ (M.copair_ext h₁.1 h₂.1) (N.copair_ext h₁.2 h₂.2)
  empty := (M.empty, N.empty)
  init Q := lift (M.init Q.1) (N.init Q.2)
  empty_ext g g' := by
    apply CartesianMonoidalCategory.hom_ext
    · exact M.empty_ext _ _
    · exact N.empty_ext _ _
  pow A Q := (M.pow A Q.1, N.pow A Q.2)
  ev A Q := lift (M.ev A Q.1) (N.ev A Q.2)
  cur g := lift (M.cur (g ≫ fst _ _)) (N.cur (g ≫ snd _ _))
  cur_ev g := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, M.cur_ev]
    · simp only [Category.assoc, lift_snd, N.cur_ev]
  pow_ext {Γ A P Q f f'} h := by
    simp only [lift_eq_lift, Category.assoc, lift_fst, lift_snd] at h
    exact CartesianMonoidalCategory.hom_ext _ _ (M.pow_ext h.1) (N.pow_ext h.2)
  cop A P := (M.cop A P.1, N.cop A P.2)
  inn A P := lift (M.inn A P.1) (N.inn A P.2)
  cocur g := lift (M.cocur (g ≫ fst _ _)) (N.cocur (g ≫ snd _ _))
  inn_cocur g := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, M.inn_cocur]
    · simp only [Category.assoc, lift_snd, N.inn_cocur]
  cop_ext {Γ A P Q g g'} h := by
    simp only [lift_eq_lift, Category.assoc, lift_fst, lift_snd] at h
    exact CartesianMonoidalCategory.hom_ext _ _ (M.cop_ext h.1) (N.cop_ext h.2)

/-- The dual of a product is the product of the duals. -/
theorem dual_product (M N : Model V) : (M.product N).dual = M.dual.product N.dual := rfl

/-- If `N` has exactly one computation of each type in each context, then `K_d` of the product
`M.product N` is `K_d` of `M`: the isomorphism is the first projection. -/
def prodKdFst (M N : Model V)
    (triv : ∀ Γ A : V, Unique (Γ ⟶ N.hom N.I (N.cop A N.I))) : (M.product N).Kd.Equiv M.Kd where
  fwd f := f ≫ fst _ _
  inv k := lift k (triv _ _).default
  inv_fwd f := by
    apply CartesianMonoidalCategory.hom_ext
    · exact lift_fst _ _
    · exact ((triv _ _).uniq _).trans ((triv _ _).uniq _).symm
  fwd_inv k := lift_fst _ _
  fwd_reidx u f := Category.assoc _ _ _
  fwd_pure v := by
    change (v ≫ lift (M.inn _ M.I) (N.inn _ N.I)) ≫ fst _ _ = v ≫ M.inn _ M.I
    rw [Category.assoc, lift_fst]
  fwd_bind f g := by
    refine (lift_fst _ _).trans ?_
    exact congrArg (M.comp _) (lift_fst _ _)
  fwd_case g₁ g₂ := Distributive.case_comp _ _ _

/-- If `M` has exactly one computation of each type in each context, then `K_d` of the product
`M.product N` is `K_d` of `N`: the isomorphism is the second projection. -/
def prodKdSnd (M N : Model V)
    (triv : ∀ Γ A : V, Unique (Γ ⟶ M.hom M.I (M.cop A M.I))) : (M.product N).Kd.Equiv N.Kd where
  fwd f := f ≫ snd _ _
  inv k := lift (triv _ _).default k
  inv_fwd f := by
    apply CartesianMonoidalCategory.hom_ext
    · exact ((triv _ _).uniq _).trans ((triv _ _).uniq _).symm
    · exact lift_snd _ _
  fwd_inv k := lift_snd _ _
  fwd_reidx u f := Category.assoc _ _ _
  fwd_pure v := by
    change (v ≫ lift (M.inn _ M.I) (N.inn _ N.I)) ≫ snd _ _ = v ≫ N.inn _ N.I
    rw [Category.assoc, lift_snd]
  fwd_bind f g := by
    refine (lift_snd _ _).trans ?_
    exact congrArg (N.comp _) (lift_snd _ _)
  fwd_case g₁ g₂ := Distributive.case_comp _ _ _

/-- The label side: if the dual of `M` has exactly one computation of each type in each context,
then `K_l` of the product `M.product N` is `K_l` of `N`. -/
def prodKlSnd (M N : Model V)
    (triv : ∀ Γ A : V, Unique (Γ ⟶ M.hom (M.pow A M.R) M.R)) : (M.product N).Kl.Equiv N.Kl :=
  prodKdSnd M.dual N.dual triv

end Model

end SSA
