module

public import Silmaril.Calculi.SSABridge.Reflection.Interpretation

/-! # Structural laws of the native interpretation -/

public section

namespace Silmaril.Calculi.SSABridge.Reflection

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Isotope.LetIter.LocallyNameless

universe u v w

variable {S : SSA.Sig} {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V]
  [SSA.Distributive V] {K : SSA.IndexedElgotFreyd.{w} V} (I : SSA.Interp S K)
  {Γ Δ : SSA.Ctx S} {A B C : S.Ty}
  {a b : Tm Empty (Op S) Γ.length}
  {l r : Tm Empty (Op S) (Γ.length + 1)} {d : Tm Empty (Op S) (Γ.length + 2)}

theorem eval_var (x : SSA.Var Γ A) :
    eval I (toIter_typed (.var x : SSA.Tm S .imp Γ A)) = K.pure (I.var x) :=
  eval_toIter I (.var x : SSA.Tm S .imp Γ A)

theorem eval_unit : eval I (Γ := Γ) (A := .unit) .unit = K.pure (toUnit _) :=
  eval_as I _ .unit rfl

theorem eval_pop (p : S.POp) (ha : Typed Γ a (S.psrc p)) :
    eval I (A := S.ptrg p) (.op (f := Op.pure p) ha) =
      K.bind (eval I ha) (K.pure (snd _ _ ≫ I.pop p)) := by
  obtain ⟨x, rfl⟩ := (toIter_image _).mpr ha
  rw [eval_toIter]
  exact eval_as I _ (.pop p x) rfl

theorem eval_eop (f : S.EOp) (ha : Typed Γ a (S.esrc f)) :
    eval I (A := S.etrg f) (.op (f := Op.imp f) ha) =
      K.bind (eval I ha) (K.reidx (snd _ _) (I.eop f)) := by
  obtain ⟨x, rfl⟩ := (toIter_image _).mpr ha
  rw [eval_toIter]
  exact eval_as I _ (.eop f x) rfl

theorem eval_let₁ (ha : Typed Γ a A) (hl : Typed (A :: Γ) l B) :
    eval I (.let₁ ha hl) = K.bind (eval I ha) (eval I hl) := by
  obtain ⟨x, rfl⟩ := (toIter_image _).mpr ha
  obtain ⟨y, rfl⟩ := (toIter_image _).mpr hl
  simpa only [eval_toIter I x, eval_toIter I y] using! eval_as I (.let₁ ha hl) (.let_ x y) rfl

/-- The left operand is evaluated first, even when both operands have effects. -/
theorem eval_pair (ha : Typed Γ a A) (hb : Typed Γ b B) :
    eval I (A := .prod A B) (.pair ha hb) =
      K.bind (eval I ha) (K.bind (K.reidx (fst _ _) (eval I hb))
        (K.pure (lift (fst _ _ ≫ snd _ _) (snd _ _)))) := by
  obtain ⟨x, rfl⟩ := (toIter_image _).mpr ha
  obtain ⟨y, rfl⟩ := (toIter_image _).mpr hb
  simpa only [eval_toIter I x, eval_toIter I y] using! eval_as I (.pair ha hb) (.pair x y) rfl

theorem eval_let₂ (ha : Typed Γ a (.prod A B)) (hd : Typed (B :: A :: Γ) d C) :
    eval I (.let₂ ha hd) =
      K.bind (eval I ha) (K.reidx (SSA.Interp.unpair _ _ _) (eval I hd)) := by
  obtain ⟨x, rfl⟩ := (toIter_image _).mpr ha
  obtain ⟨y, rfl⟩ := (toIter_image _).mpr hd
  simpa only [eval_toIter I x, eval_toIter I y] using! eval_as I (.let₂ ha hd) (.letpair x y) rfl

theorem eval_inl (ha : Typed Γ a A) :
    eval I (A := .sum A B) (.inl ha) =
      K.bind (eval I ha) (K.pure (snd _ _ ≫ SSA.Distributive.inl _ _)) := by
  obtain ⟨x, rfl⟩ := (toIter_image _).mpr ha
  rw [eval_toIter]
  exact eval_as I _ (.inl x) rfl

theorem eval_inr (hb : Typed Γ b B) :
    eval I (A := .sum A B) (.inr hb) =
      K.bind (eval I hb) (K.pure (snd _ _ ≫ SSA.Distributive.inr _ _)) := by
  obtain ⟨y, rfl⟩ := (toIter_image _).mpr hb
  rw [eval_toIter]
  exact eval_as I _ (.inr y) rfl

theorem eval_case (ha : Typed Γ a (.sum A B)) (hl : Typed (A :: Γ) l C) (hr : Typed (B :: Γ) r C) :
    eval I (.case ha hl hr) = K.bind (eval I ha) (K.case (eval I hl) (eval I hr)) := by
  obtain ⟨x, rfl⟩ := (toIter_image _).mpr ha
  obtain ⟨y, rfl⟩ := (toIter_image _).mpr hl
  obtain ⟨z, rfl⟩ := (toIter_image _).mpr hr
  simpa only [eval_toIter] using! eval_as I (.case ha hl hr) (.case x y z) rfl

/-- Eliminate the empty type only *after* the computation producing it. -/
theorem eval_abort (ha : Typed Γ a .zero) :
    eval I (A := A) (.abort ha) = K.bind (eval I ha) K.abort := by
  obtain ⟨x, rfl⟩ := (toIter_image _).mpr ha
  rw [eval_toIter]
  exact eval_as I _ (.abort x) rfl

/-- Evaluate the initializer once, then iterate with the ambient context as parameter. -/
theorem eval_iter (ha : Typed Γ a A) (hl : Typed (A :: Γ) l (.sum B A)) :
    eval I (A := B) (.iter ha hl) = K.bind (eval I ha) (K.iter (eval I hl)) := by
  obtain ⟨x, rfl⟩ := (toIter_image _).mpr ha
  obtain ⟨y, rfl⟩ := (toIter_image _).mpr hl
  simpa only [eval_toIter I x, eval_toIter I y] using! eval_as I (.iter ha hl) (.iter x y) rfl

theorem eval_rename (ha : Typed Γ a A) (ρ : SSA.Ren Γ Δ) :
    eval I (ha.renameAlong (renMap_typed ρ)) = K.reidx (I.ren ρ) (eval I ha) := by
  obtain ⟨x, rfl⟩ := (toIter_image _).mpr ha
  rw [eval_toIter, ← I.interp_ren]
  exact eval_as I _ _ (toIter_ren x ρ)

theorem eval_subst (ha : Typed Γ a A) (σ : SSA.Subst Γ Δ) :
    eval I (ha.bsubst (substitution_typed σ).typed) = K.reidx (I.subst σ) (eval I ha) := by
  obtain ⟨x, rfl⟩ := (toIter_image _).mpr ha
  rw [eval_toIter, ← I.interp_subst]
  exact eval_as I _ _ (toIter_subst x σ)

end Silmaril.Calculi.SSABridge.Reflection
