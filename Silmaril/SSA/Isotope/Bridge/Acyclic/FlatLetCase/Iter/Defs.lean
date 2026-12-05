module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Iter.Region.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Categorical.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.LabelRenaming.Defs

/-! # Flat CFG code as LetIter code

`flatTm` compiles the code of a flat block or entry (`Flat Φ (blocks + exits) n`,
`let` and `case` over exact LetCase operands, ending in jumps) to a LetIter
term of type `coprod (packed exits) (packed block parameters)`: a jump to a
block `i < blocks` becomes `inr` of its argument packed at position `i`, and
a jump to `blocks + j` becomes `inl` of its argument packed at position `j`
of the original ordered exit list. `Body.iterD` is its exact LetIter typing.

`decodeAll` is the value arrow sending that packed result back to the
original label coproduct `labelObj M (List.ofFn (append R D))`.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open CategoryTheory CategoryTheory.Limits
open SSA.FiniteSum (append)
open LambdaSSA.Region (packedExitType)
open LambdaSSA.Semantics.Categorical (labelObj labelMap unpackLabel)
open LetIter.Semantics.Categorical (TypeModel)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer
open Positional.Iter (inj injD embedD)

universe u w h

variable {τ Φ : Type u} [TypeFormers τ] [HasTy Φ τ] {blocks exits : Nat}

/-- Route a jump argument to its packed local or outward summand. -/
def routeTm {m : Nat} (i : Fin (blocks + exits)) (v : ITm Empty Φ m) : ITm Empty Φ m :=
  if i.val < blocks then .inr (inj i.val v) else .inl (inj (i.val - blocks) v)

/-- Compile flat code; jumps are routed by `routeTm`. -/
def flatTm : {m : Nat} → Flat Φ (blocks + exits) m → ITm Empty Φ m
  | _, .br i a => routeTm i (Morphism.CaseIter.embed a)
  | _, .let₁ a b => .let₁ (Morphism.CaseIter.embed a) (flatTm b)
  | _, .let₂ a b => .let₂ (Morphism.CaseIter.embed a) (flatTm b)
  | _, .case e l r => .case (Morphism.CaseIter.embed e) (flatTm l) (flatTm r)

/-- The compiled code's result type. -/
abbrev flatTy (R : Fin blocks → τ) (D : Fin exits → τ) : τ :=
  Silmaril.coprod (packedExitType (List.ofFn D)) (packedExitType (List.ofFn R))

/-- Transport a derivation along an equality of terms. -/
def castTm {m : Nat} {β : BoundCtx τ m} {t t' : ITm Empty Φ m} {A : τ} (e : t = t')
    (d : IDer Φ (Ctx.nil : Ctx Empty τ) β t A) : IDer Φ (Ctx.nil : Ctx Empty τ) β t' A :=
  e ▸ d

omit [TypeFormers τ] [HasTy Φ τ] in
theorem append_local {R : Fin blocks → τ} {D : Fin exits → τ} (i : Fin (blocks + exits))
    (hb : i.val < blocks) : At (List.ofFn R) i.val (append R D i) := by
  have e : i = Fin.castAdd exits ⟨i.val, hb⟩ := Fin.ext rfl
  rw [e, SSA.FiniteSum.append_left]
  simp [At, hb]

omit [TypeFormers τ] [HasTy Φ τ] in
theorem append_exit {R : Fin blocks → τ} {D : Fin exits → τ} (i : Fin (blocks + exits))
    (hb : ¬ i.val < blocks) : At (List.ofFn D) (i.val - blocks) (append R D i) := by
  have hlt : i.val - blocks < exits := by omega
  have e : i = Fin.natAdd blocks ⟨i.val - blocks, hlt⟩ := Fin.ext (by simp; omega)
  rw [e, SSA.FiniteSum.append_right]
  simp [At, hlt]

/-- The exact LetIter typing of compiled flat code. -/
def Body.iterD {R : Fin blocks → τ} {D : Fin exits → τ} :
    {m : Nat} → {γ : BoundCtx τ m} → {f : Flat Φ (blocks + exits) m} →
      Body Φ (append R D) γ f → IDer Φ (Ctx.nil : Ctx Empty τ) γ (flatTm f) (flatTy R D)
  | _, _, _, .br i a =>
      if hb : i.val < blocks then
        castTm (by simp [flatTm, routeTm, hb]) (.inr (injD i.val (append_local i hb) (embedD a.2)))
      else
        castTm (by simp [flatTm, routeTm, hb]) (.inl (injD (i.val - blocks) (append_exit i hb) (embedD a.2)))
  | _, _, _, .let₁ a tail => .let₁ (embedD a.2) tail.iterD
  | _, _, _, .let₂ a tail => .let₂ (embedD a.2) tail.iterD
  | _, _, _, .case e left right => .case (embedD e.2) left.iterD right.iterD

section Decode

variable {V : Type w} [Category.{h} V] [CartesianMonoidalCategory V] [HasFiniteCoproducts V]
  (M : TypeModel τ V)

omit [TypeFormers τ] [HasTy Φ τ] in
theorem ren_local (R : Fin blocks → τ) (D : Fin exits → τ) :
    Ren (List.ofFn R) (List.ofFn (append R D)) id := by
  intro i A h
  simp only [At, SSA.FiniteSum.ofFn_append, id] at h ⊢
  rw [List.getElem?_append_left (by
    have := (List.getElem?_eq_some_iff.mp h).1
    exact this)]
  exact h

omit [TypeFormers τ] [HasTy Φ τ] in
theorem ren_exit (R : Fin blocks → τ) (D : Fin exits → τ) :
    Ren (List.ofFn D) (List.ofFn (append R D)) (blocks + ·) := by
  intro i A h
  simp only [At, SSA.FiniteSum.ofFn_append] at h ⊢
  rw [List.getElem?_append_right (by simp)]
  simpa using h

/-- Decode the packed result of compiled code into the original label coproduct. -/
noncomputable def decodeAll (R : Fin blocks → τ) (D : Fin exits → τ) :
    M.obj (flatTy R D) ⟶ labelObj M (List.ofFn (append R D)) :=
  (M.coprodIso _ _).hom ≫ coprod.desc (unpackLabel M (List.ofFn D) ≫ labelMap M (ren_exit R D))
    (unpackLabel M (List.ofFn R) ≫ labelMap M (ren_local R D))

end Decode

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
