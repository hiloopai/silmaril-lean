module

public import Silmaril.SSA.IndexedLambdaSSA.Typing.Thms
public import Silmaril.SSA.IndexedProducts.Coherence

/-!
# Reindexing and flattening already computed values

The layout is an explicit enumeration. For ordered rows one can use
`finSigmaFinEquiv`, including rows of length zero.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA

open Silmaril.Isotope

universe u v w x y

variable {p : Profile} {Φ : Type u} {α : Type v} {σ : Type w} {ν : Type x} {τ : Type y}
  {k l n : Nat} (src : Spelling p k) (dst : Spelling p l) (e : Fin l ≃ Fin k)
  {size : Fin k → Nat} (row : ∀ i, Spelling p (size i)) (flat : (Σ i, Fin (size i)) ≃ Fin l)

namespace Expr

/-- Bind the producer before permuting fields. -/
def permuteProd (a : Expr p Φ) : Expr p Φ :=
  .let₁ a (.tuple dst (fun i => .get src (e i) (.var 0)))

/-- Transport a tag in the opposite direction to the field lookup. -/
def permuteSum (a : Expr p Φ) : Expr p Φ :=
  .matchSum src a (fun i => .inj dst (e.symm i) (.var 0))

def flattenProd (a : Expr p Φ) : Expr p Φ :=
  .let₁ a (.tuple dst fun i =>
    let j := flat.symm i
    .get (row j.1) j.2 (.get src j.1 (.var 0)))

def flattenSum (a : Expr p Φ) : Expr p Φ :=
  .matchSum src a (fun i => .matchSum (row i) (.var 0)
    (fun j => .inj dst (flat ⟨i, j⟩) (.var 0)))

variable [TypeFormers τ] [HasTy Φ τ] {Γ : List τ} {a : Expr p Φ}

theorem typed_permuteProd (A : Fin k → τ) (h : Typed Γ a (prodTy A)) :
    Typed Γ (permuteProd src dst e a) (prodTy (A ∘ e)) :=
  .let₁ h (.tuple _ (fun _ => .get A (.var rfl)))

theorem typed_permuteSum (A : Fin k → τ) (h : Typed Γ a (sumTy A)) :
    Typed Γ (permuteSum src dst e a) (sumTy (A ∘ e)) :=
  .matchSum A h (fun i => .inj (A ∘ e) (by
    simp only [Function.comp_apply, Equiv.apply_symm_apply]; exact .var rfl))

theorem typed_flattenProd (A : (Σ i, Fin (size i)) → τ)
    (h : Typed Γ a (prodTy (fun i => prodTy (fun j => A ⟨i, j⟩)))) :
    Typed Γ (flattenProd src dst row flat a) (prodTy (A ∘ flat.symm)) :=
  .let₁ h (.tuple _ (fun i => .get (fun j => A ⟨(flat.symm i).1, j⟩)
    (.get (fun i => prodTy (fun j => A ⟨i, j⟩)) (.var rfl))))

theorem typed_flattenSum (A : (Σ i, Fin (size i)) → τ)
    (h : Typed Γ a (sumTy (fun i => sumTy (fun j => A ⟨i, j⟩)))) :
    Typed Γ (flattenSum src dst row flat a) (sumTy (A ∘ flat.symm)) :=
  .matchSum _ h (fun i => .matchSum (fun j => A ⟨i, j⟩) (.var rfl) (fun _ =>
    .inj (A ∘ flat.symm) (by simp only [Function.comp_apply, Equiv.symm_apply_apply]; exact .var rfl)))

end Expr

namespace Iter

/-- Bind the producer before permuting fields. -/
def permuteProd (a : Iter p ν Φ n) : Iter p ν Φ n :=
  .let₁ a (.tuple dst (fun i => .get src (e i) (.bv 0)))

/-- Transport a tag in the opposite direction to the field lookup. -/
def permuteSum (a : Iter p ν Φ n) : Iter p ν Φ n :=
  .matchSum src a (fun i => .inj dst (e.symm i) (.bv 0))

def flattenProd (a : Iter p ν Φ n) : Iter p ν Φ n :=
  .let₁ a (.tuple dst fun i =>
    let j := flat.symm i
    .get (row j.1) j.2 (.get src j.1 (.bv 0)))

def flattenSum (a : Iter p ν Φ n) : Iter p ν Φ n :=
  .matchSum src a (fun i => .matchSum (row i) (.bv 0)
    (fun j => .inj dst (flat ⟨i, j⟩) (.bv 0)))

variable [TypeFormers τ] [HasTy Φ τ] [DecidableEq ν] {Γ : Ctx ν τ} {β : BoundCtx τ n} {a : Iter p ν Φ n}

theorem typed_permuteProd (A : Fin k → τ) (h : Typed Γ β a (prodTy A)) :
    Typed Γ β (permuteProd src dst e a) (prodTy (A ∘ e)) :=
  .let₁ h (.tuple _ (fun _ => .get A .bv))

theorem typed_permuteSum (A : Fin k → τ) (h : Typed Γ β a (sumTy A)) :
    Typed Γ β (permuteSum src dst e a) (sumTy (A ∘ e)) :=
  .matchSum A h (fun i => .inj (A ∘ e) (by
    simp only [Function.comp_apply, Equiv.apply_symm_apply]; exact .bv))

theorem typed_flattenProd (A : (Σ i, Fin (size i)) → τ)
    (h : Typed Γ β a (prodTy (fun i => prodTy (fun j => A ⟨i, j⟩)))) :
    Typed Γ β (flattenProd src dst row flat a) (prodTy (A ∘ flat.symm)) :=
  .let₁ h (.tuple _ (fun i => .get (fun j => A ⟨(flat.symm i).1, j⟩)
    (.get (fun i => prodTy (fun j => A ⟨i, j⟩)) .bv)))

theorem typed_flattenSum (A : (Σ i, Fin (size i)) → τ)
    (h : Typed Γ β a (sumTy (fun i => sumTy (fun j => A ⟨i, j⟩)))) :
    Typed Γ β (flattenSum src dst row flat a) (sumTy (A ∘ flat.symm)) :=
  .matchSum _ h (fun i => .matchSum (fun j => A ⟨i, j⟩) .bv (fun _ =>
    .inj (A ∘ flat.symm) (by simp only [Function.comp_apply, Equiv.symm_apply_apply]; exact .bv)))

end Iter

end Silmaril.SSA.IndexedLambdaSSA
