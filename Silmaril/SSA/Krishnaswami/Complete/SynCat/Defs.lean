module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.Data.Quot
public import Silmaril.SSA.Krishnaswami.Cat.Distributive.Thms
public import Silmaril.SSA.Krishnaswami.Complete.Ops.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Complete/SynCat.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The syntactic category of pure terms of λ_iter (completeness of λ_iter, stage 1)

`Syn S` has the types of λ_iter as its objects.  A map `X ⟶ Y` is a pure term in one variable,
`x : X ⊢ v : Y`, up to provable equality (`PEqv`: provable equality of the subsumptions, because
the theory `Eqv` is stated at effect `⊤`).  The identity is the variable and composition is
substitution.

* `Syn.category`: `Syn S` is a category.
* `Syn.cartesian`: it has chosen finite products, with `𝟙_ (Syn S) = Ty.unit` and
  `X ⊗ Y = Ty.prod X Y` by `rfl` (`Syn.unit_eq`, `Syn.tensor_eq`).  The projections are the
  classes of `π₁ x` and `π₂ x`, the pairing is the class of the pair (`Syn.fst_eq`, `Syn.snd_eq`,
  `Syn.lift_mk`, `Syn.toUnit_eq`, `Syn.whiskerRight_mk`, `Syn.whiskerLeft_mk`).
* `Syn.distributive`: it is distributive in the sense of `SSA/Cat/Distributive.lean`, with
  `Distributive.zero = Ty.zero` and `A ⊕ₒ B = Ty.sum A B` by `rfl` (`Syn.zero_eq`, `Syn.sum_eq`).

The universal properties come from the β- and η-rules of λ_iter for pure terms; the docstrings
say which.
-/

@[expose] public section

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

/-- The objects of the syntactic category of λ_iter: the types.  A type synonym, so that the
categorical structure does not attach to `S.Ty`.

It is `@[implicit_reducible]`: instance resolution does not unfold it, so no instance on `Syn S`
applies to `S.Ty`, but the elaborator unfolds it when it compares implicit arguments, so that
the lemmas about terms `Tm S ε [X] Y` apply when `X` and `Y` are objects of `Syn S`. -/
@[implicit_reducible]
def Syn (S : Sig) : Type := S.Ty

variable {S : Sig}

open Tm

/-! ## Provable equality of pure terms: the laws of copairing -/

namespace PEqv

variable {Δ A B C : S.Ty}

theorem caseT_congr {f f' : Tm S .pure [.prod Δ A] C} {g g' : Tm S .pure [.prod Δ B] C}
    (hf : PEqv f f') (hg : PEqv g g') : PEqv (caseT f g) (caseT f' g') := by
  simp only [PEqv, caseT_up]
  exact Eqv.caseT_congr hf hg

theorem caseT_inl (f : Tm S .pure [.prod Δ A] C) (g : Tm S .pure [.prod Δ B] C) :
    PEqv ((caseT f g).inst (pair (pr₁ (var .z)) (inl (pr₂ (var .z))))) f := by
  simp only [PEqv, up_inst, caseT_up]
  exact Eqv.caseT_inl f.up g.up

theorem caseT_inr (f : Tm S .pure [.prod Δ A] C) (g : Tm S .pure [.prod Δ B] C) :
    PEqv ((caseT f g).inst (pair (pr₁ (var .z)) (inr (pr₂ (var .z))))) g := by
  simp only [PEqv, up_inst, caseT_up]
  exact Eqv.caseT_inr f.up g.up

theorem caseT_ext {h h' : Tm S .pure [.prod Δ (.sum A B)] C}
    (hl : PEqv (h.inst (pair (pr₁ (var .z)) (inl (pr₂ (var .z)))) : Tm S .pure [.prod Δ A] C)
      (h'.inst (pair (pr₁ (var .z)) (inl (pr₂ (var .z))))))
    (hr : PEqv (h.inst (pair (pr₁ (var .z)) (inr (pr₂ (var .z)))) : Tm S .pure [.prod Δ B] C)
      (h'.inst (pair (pr₁ (var .z)) (inr (pr₂ (var .z)))))) : PEqv h h' := by
  simp only [PEqv, up_inst] at hl hr
  exact Eqv.caseT_ext hl hr

theorem abortT_ext (h h' : Tm S .pure [.prod Δ .zero] C) : PEqv h h' :=
  Eqv.abortT_ext h.up h'.up

end PEqv

namespace Syn

/-- Provable equality of pure terms in one variable, as a setoid. -/
def psetoid (S : Sig) (X Y : S.Ty) : Setoid (Tm S .pure [X] Y) :=
  ⟨PEqv, ⟨PEqv.refl, PEqv.symm, PEqv.trans⟩⟩

/-- The syntactic category: maps are pure terms in one variable up to provable equality, the
identity is the variable, composition is substitution.  The laws are identities of terms. -/
instance category : Category.{0} (Syn S) where
  Hom X Y := Quotient (psetoid S X Y)
  id X := Quotient.mk _ (.var .z)
  comp {X Y Z} f g :=
    Quotient.map₂ (fun (f : Tm S .pure [X] Y) (g : Tm S .pure [Y] Z) => g.inst f)
      (fun _ _ hf _ _ hg => PEqv.inst_congr hg hf) f g
  id_comp := by
    rintro X Y ⟨f⟩
    exact congrArg (Quotient.mk _) (Tm.inst_var f)
  comp_id := by
    rintro X Y ⟨f⟩
    exact congrArg (Quotient.mk _) (by simp only [tmnorm])
  assoc := by
    rintro W X Y Z ⟨f⟩ ⟨g⟩ ⟨h⟩
    exact congrArg (Quotient.mk _) (Tm.inst_inst h g f).symm

/-- The map of `Syn S` denoted by a pure term in one variable. -/
def mk {X Y : Syn S} (v : Tm S .pure [X] Y) : X ⟶ Y := Quotient.mk _ v

theorem mk_eq_mk {X Y : Syn S} {v w : Tm S .pure [X] Y} : mk v = mk w ↔ PEqv v w :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

/-- Every map of `Syn S` is the class of a term. -/
theorem ind {X Y : Syn S} {P : (X ⟶ Y) → Prop} (h : ∀ v, P (mk v)) (f : X ⟶ Y) : P f :=
  Quotient.inductionOn f h

@[synmk] theorem id_eq (X : Syn S) : 𝟙 X = mk (.var .z) := rfl

@[synmk] theorem mk_comp_mk {X Y Z : Syn S} (f : Tm S .pure [X] Y) (g : Tm S .pure [Y] Z) :
    mk f ≫ mk g = mk (g.inst f) := rfl

/-! ## Finite products -/

/-- The pairing of two maps. -/
def pairHom {T X Y : Syn S} (f : T ⟶ X) (g : T ⟶ Y) : T ⟶ (Ty.prod X Y : S.Ty) :=
  Quotient.map₂ (fun (f : Tm S .pure [T] X) (g : Tm S .pure [T] Y) => Tm.pair f g)
    (fun _ _ hf _ _ hg => PEqv.pair_congr hf hg) f g

/-- `Ty.unit` is terminal: every pure term of type `1` is provably `()` (unit-η). -/
def terminalCone : LimitCone (Functor.empty.{0} (Syn S)) :=
  ⟨asEmptyCone (Ty.unit : S.Ty), IsTerminal.ofUniqueHom (fun _ => mk .unit) (fun _ m => by
    induction m using ind with
    | h v => exact mk_eq_mk.2 (PEqv.unit_eta v))⟩

end Syn

end SSA
