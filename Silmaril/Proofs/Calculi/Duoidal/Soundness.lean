module

public import Silmaril.Calculi.Duoidal.Interpretation

public section

namespace Silmaril.Calculi.Duoidal.Proofs

universe u v w x

variable {S : Signature.{u, v}} {O : Type w} {Γ : Context S}
variable {A B : Obj S.Atom} {f g : Term S A B}

theorem eqv_sound {M : Model.{w, x} O} (E : Interpretation S M)
    (valid : E.SatisfiesEquations Γ) (h : Eqv Γ f g) : E.eval f = E.eval g := by
  induction h with
  | premise h => exact valid h
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp _ _ ih₁ ih₂ =>
    change M.category.comp _ _ = M.category.comp _ _
    exact congr (congrArg M.category.comp ih₁) ih₂
  | tensor t _ _ ih₁ ih₂ =>
    change (M.monoidal t).map _ _ = (M.monoidal t).map _ _
    exact congr (congrArg (M.monoidal t).map ih₁) ih₂
  | id_comp f => exact M.category.id_comp (E.eval f)
  | comp_id f => exact M.category.comp_id (E.eval f)
  | comp_assoc f g h => exact M.category.comp_assoc (E.eval f) (E.eval g) (E.eval h)
  | tensor_id t a b => exact (M.monoidal t).map_id (E.obj a) (E.obj b)
  | tensor_comp t f g h k =>
    exact (M.monoidal t).map_comp (E.eval f) (E.eval g) (E.eval h) (E.eval k)
  | assoc_natural t f g h =>
    exact (M.monoidal t).assoc_natural (E.eval f) (E.eval g) (E.eval h)
  | leftUnitor_natural t f => exact (M.monoidal t).leftUnitor_natural (E.eval f)
  | rightUnitor_natural t f => exact (M.monoidal t).rightUnitor_natural (E.eval f)
  | assoc_hom_inv t a b c => exact ((M.monoidal t).assoc (E.obj a) (E.obj b) (E.obj c)).hom_inv
  | assoc_inv_hom t a b c => exact ((M.monoidal t).assoc (E.obj a) (E.obj b) (E.obj c)).inv_hom
  | leftUnitor_hom_inv t a => exact ((M.monoidal t).leftUnitor (E.obj a)).hom_inv
  | leftUnitor_inv_hom t a => exact ((M.monoidal t).leftUnitor (E.obj a)).inv_hom
  | rightUnitor_hom_inv t a => exact ((M.monoidal t).rightUnitor (E.obj a)).hom_inv
  | rightUnitor_inv_hom t a => exact ((M.monoidal t).rightUnitor (E.obj a)).inv_hom
  | triangle t a b => exact (M.monoidal t).triangle (E.obj a) (E.obj b)
  | pentagon t a b c d => exact (M.monoidal t).pentagon (E.obj a) (E.obj b) (E.obj c) (E.obj d)
  | chi_natural f g h k => exact M.duoidal.chi_natural (E.eval f) (E.eval g) (E.eval h) (E.eval k)
  | chi_assoc a b c d e f =>
    exact M.duoidal.chi_assoc (E.obj a) (E.obj b) (E.obj c) (E.obj d) (E.obj e) (E.obj f)
  | chi_leftUnit a b => exact M.duoidal.chi_leftUnit (E.obj a) (E.obj b)
  | chi_rightUnit a b => exact M.duoidal.chi_rightUnit (E.obj a) (E.obj b)
  | mu_assoc => exact M.duoidal.mu_assoc
  | mu_leftUnit => exact M.duoidal.mu_leftUnit
  | mu_rightUnit => exact M.duoidal.mu_rightUnit
  | par_assoc_binary a b c d e f =>
    exact M.duoidal.par_assoc_binary (E.obj a) (E.obj b) (E.obj c) (E.obj d) (E.obj e) (E.obj f)
  | par_assoc_nullary => exact M.duoidal.par_assoc_nullary
  | par_leftUnitor_binary a b => exact M.duoidal.par_leftUnitor_binary (E.obj a) (E.obj b)
  | par_leftUnitor_nullary => exact M.duoidal.par_leftUnitor_nullary
  | par_rightUnitor_binary a b => exact M.duoidal.par_rightUnitor_binary (E.obj a) (E.obj b)
  | par_rightUnitor_nullary => exact M.duoidal.par_rightUnitor_nullary

theorem refines_sound (M : PosModel.{w, x} O) (E : Interpretation S M.toModel)
    (valid : Satisfies M E Γ) (h : Refines Γ f g) : M.le (E.eval f) (E.eval g) := by
  induction h with
  | premise h => exact valid.refinements h
  | of_eqv h =>
    rw [eqv_sound E valid.equations h]
    exact M.le_refl _
  | trans _ _ ih₁ ih₂ => exact M.le_trans ih₁ ih₂
  | comp _ _ ih₁ ih₂ => exact M.comp_mono ih₁ ih₂
  | tensor t _ _ ih₁ ih₂ =>
    cases t
    · exact M.seq_mono ih₁ ih₂
    · exact M.par_mono ih₁ ih₂

end Silmaril.Calculi.Duoidal.Proofs
