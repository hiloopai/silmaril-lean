module

public import Silmaril.SSA.HigherEEC.Sound
public import Silmaril.SSA.Krishnaswami.Cat.ElgotMonad.Thms

/-! # Procedure values in a model realizing a strong monad -/

@[expose] public section

namespace Silmaril.SSA.HigherEEC

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open _root_.SSA (Model Distributive StrongMonad)
open StrongIndexed.Closed (unc unc_comp)

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {M : Model V} {T : StrongMonad V} (d : M.Kd.Equiv T.toIndexedFreyd)
  {A B C : V} {P Q R : M.Obj} (p : Model.Copow M M.I A P) (q : Model.Copow M M.I B Q)

/-- Maps between copowers in any indexed presentation of the direct fragment.
Use the opposite model for labels. -/
def indexedProcedure {K : _root_.SSA.IndexedFreyd V} (d : M.Kd.Equiv K)
    (p : Model.Copow M M.I A P) (q : Model.Copow M M.I B Q) (Γ : V) :
    (Γ ⟶ M.hom P Q) ≃ K.Hom (Γ ⊗ A) B where
  toFun t := d.fwd (Model.toK p q t)
  invFun f := Model.ofK p q (d.inv f)
  left_inv t := (congrArg (Model.ofK p q) (d.inv_fwd _)).trans (Model.ofK_toK p q t)
  right_inv f := (congrArg d.fwd (Model.toK_ofK p q _)).trans (d.fwd_inv f)

theorem indexedProcedure_reidx {K : _root_.SSA.IndexedFreyd V} (d : M.Kd.Equiv K)
    (p : Model.Copow M M.I A P) (q : Model.Copow M M.I B Q)
    {Δ Γ : V} (s : Δ ⟶ Γ) (t : Γ ⟶ M.hom P Q) :
    indexedProcedure d p q Δ (s ≫ t) = K.reidx (s ▷ A) (indexedProcedure d p q Γ t) :=
  (congrArg d.fwd (Model.toK_reidx p q s t)).trans (d.fwd_reidx _ _)

theorem indexedProcedure_seq {K : _root_.SSA.IndexedFreyd V} (d : M.Kd.Equiv K)
    (p : Model.Copow M M.I A P) (q : Model.Copow M M.I B Q) (r : Model.Copow M M.I C R)
    {Γ : V} (f : Γ ⟶ M.hom P Q) (g : Γ ⟶ M.hom Q R) :
    indexedProcedure d p r Γ (M.comp f g) = K.bind (indexedProcedure d p q Γ f)
      (K.reidx (fst Γ A ▷ B) (indexedProcedure d q r Γ g)) := by
  change d.fwd (Model.toK p r (M.comp f g)) = _
  rw [Model.toK_comp p q r, d.fwd_bind, d.fwd_reidx]
  rfl

/-- In a monadic presentation these are exactly the Kleisli functions. -/
def procedure (Γ : V) : (Γ ⟶ M.hom P Q) ≃ (Γ ⊗ A ⟶ T.obj B) :=
  indexedProcedure d p q Γ

variable {Δ Γ : V}

theorem procedure_reidx (s : Δ ⟶ Γ) (t : Γ ⟶ M.hom P Q) :
    procedure d p q Δ (s ≫ t) = s ▷ A ≫ procedure d p q Γ t :=
  indexedProcedure_reidx d p q s t

theorem procedure_pure (w : Γ ⊗ A ⟶ B) :
    procedure d p q Γ (Model.ofK p q (M.Kd.pure w)) = w ≫ T.unit B :=
  (congrArg d.fwd (Model.toK_ofK p q _)).trans (d.fwd_pure w)

theorem procedure_seq (r : Model.Copow M M.I C R) (f : Γ ⟶ M.hom P Q) (g : Γ ⟶ M.hom Q R) :
    procedure d p r Γ (M.comp f g) =
      T.toIndexedFreyd.bind (procedure d p q Γ f) (fst Γ A ▷ B ≫ procedure d q r Γ g) :=
  indexedProcedure_seq d p q r f g

section Closed

variable [MonoidalClosed V]

/-- Curry the payload. The context remains free. -/
def curProcedure (Γ : V) : (Γ ⟶ M.hom P Q) ≃ (Γ ⟶ (ihom A).obj (T.obj B)) :=
  (procedure d p q Γ).trans (unc Γ A _).symm

theorem curProcedure_reidx (s : Δ ⟶ Γ) (t : Γ ⟶ M.hom P Q) :
    curProcedure d p q Δ (s ≫ t) = s ≫ curProcedure d p q Γ t := by
  apply (unc Δ A _).injective
  simp only [curProcedure, Equiv.trans_apply, unc_comp, Equiv.apply_symm_apply, procedure_reidx]

theorem curProcedure_symm_reidx (s : Δ ⟶ Γ) (t : Γ ⟶ (ihom A).obj (T.obj B)) :
    (curProcedure d p q Δ).symm (s ≫ t) = s ≫ (curProcedure d p q Γ).symm t := by
  apply (curProcedure d p q Δ).injective
  rw [Equiv.apply_symm_apply, curProcedure_reidx, Equiv.apply_symm_apply]

/-- Object comparison, valid even without enough global elements. -/
def procedureIso : M.hom P Q ≅ (ihom A).obj (T.obj B) where
  hom := curProcedure d p q _ (𝟙 _)
  inv := (curProcedure d p q _).symm (𝟙 _)
  hom_inv_id := by rw [← curProcedure_symm_reidx, Category.comp_id, Equiv.symm_apply_apply]
  inv_hom_id := by rw [← curProcedure_reidx, Category.comp_id, Equiv.apply_symm_apply]

theorem procedureIso_apply (f : Γ ⟶ M.hom P Q) :
    unc Γ A _ (f ≫ (procedureIso d p q).hom) = procedure d p q Γ f := by
  change unc Γ A _ (f ≫ curProcedure d p q _ (𝟙 _)) = _
  rw [← curProcedure_reidx, Category.comp_id]
  exact Equiv.apply_symm_apply _ _

end Closed
end Silmaril.SSA.HigherEEC
