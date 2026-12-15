module

public import Silmaril.SSA.Krishnaswami.EEC.Dual.Thms
public import Silmaril.SSA.Krishnaswami.EEC.SemSubst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/EEC/DualSem.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# EEC†: the dual model interprets the self-translation (proofs.md §8.8)

For an Elgot model `M` and an interpretation `I` of the signature in `M`, `I.dual` is the
interpretation in the dual model `M.dual` with the same base types and pure instructions, and with
the two interpretations of each effectful instruction exchanged.  Theorem 8.8:

* `interpV_dual`: `⟦v⟧` in `M⋆` is `⟦vᵛ⟧` in `M`;
* `interpC_dual`: `⟦t⟧` in `M⋆` is `⟦tᶜ⟧` in `M`;
* `interpV_dual'`, `interpC_dual'` (the corollary): `⟦v⟧` in `M` is `⟦vᵛ⟧` in `M⋆`, and `⟦t⟧` in
  `M` is `⟦tᶜ⟧` in `M⋆`, because `M⋆⋆` is `M` and `I.dual.dual = I`.

## Formulation

The two sides of each equation are maps between objects that are equal only propositionally:
`⟦A⟧` in `M⋆` is `⟦Aᵛ⟧` in `M` by induction on `A` (`vty_dual`, `cty_dual`; proofs.md §8.4), and
both sides are stuck at a type variable.  So the theorems are stated with heterogeneous
equality, `HEq (I.dual.interpC t) (I.interpC t.dc)`, next to the equations between the objects
(`Interp.vt_dual`, `Interp.ct_dual`, `Interp.ctx_dual`, `Interp.stp_dual`).  The same statements
with explicit transports along these equations are `interpV_dual_eq` and `interpC_dual_eq`, and
`interpC_dc_eq_iff` is the consequence that needs no transport: two computations have the same
denotation in `M⋆` iff their translations have the same denotation in `M`.

For the same reason `I.dual` transports the interpretations of the instructions along
`vty_ofTy_dual`: the denotation of a data type does not depend on the model (`vty_ofTy`), but
this too holds only propositionally at a type variable.

## Proof

The induction is carried out for the relations `HEqV` and `Model.HEqC`, which bundle a
heterogeneous equality of maps with the equalities of their objects.  Every operation of a model
preserves them (section "Maps equal up to equality of objects"); these are congruences, proved
by substituting the equalities.  With them each clause is the corresponding line of the table
in proofs.md §8.8: the right side is computed by `interpC_ssubst` (proofs.md §8.5) and
`Model.id_comp`, the left side is the clause of the interpretation read in `M`, and the two
have the same shape.  For iter and fix the copower structures of the returner types in `M⋆` are
those of the label types in `M` (`retCopow_dual`, `labCopow_dual`): "`φ` in `M⋆` is built as `ψ`
in `M`".
-/

@[expose] public section

universe v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

/-! ## Maps equal up to equality of objects -/

section HEqVDef

variable {V : Type u} [Category.{v} V]

/-- `f` and `f'` are the same map of `V`, between equal objects. -/
structure HEqV {X Y X' Y' : V} (f : X ⟶ Y) (f' : X' ⟶ Y') : Prop where
  src : X = X'
  tgt : Y = Y'
  heq : HEq f f'

namespace HEqV

variable {X Y Z X' Y' Z' : V}

protected theorem rfl {f : X ⟶ Y} : HEqV f f := ⟨rfl, rfl, HEq.rfl⟩

theorem eq {f f' : X ⟶ Y} (h : HEqV f f') : f = f' := eq_of_heq h.heq

theorem symm {f : X ⟶ Y} {f' : X' ⟶ Y'} (h : HEqV f f') : HEqV f' f :=
  ⟨h.src.symm, h.tgt.symm, h.heq.symm⟩

theorem trans {X'' Y'' : V} {f : X ⟶ Y} {f' : X' ⟶ Y'} {f'' : X'' ⟶ Y''} (h : HEqV f f')
    (h' : HEqV f' f'') : HEqV f f'' :=
  ⟨h.src.trans h'.src, h.tgt.trans h'.tgt, h.heq.trans h'.heq⟩

end HEqV

end HEqVDef

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

namespace Model

/-- `f` and `f'` are the same map of the computation category in a context: the contexts are
equal, the sources are equal and the targets are equal. -/
structure HEqC (M : Model V) {Γ Γ' : V} {P Q P' Q' : M.Obj} (f : Γ ⟶ M.hom P Q)
    (f' : Γ' ⟶ M.hom P' Q') : Prop where
  ctx : Γ = Γ'
  src : P = P'
  tgt : Q = Q'
  heq : HEq f f'

end Model

namespace EEC

namespace Interp

variable {S : Sig} {M : ElgotModel V} (I : Interp S M)

/-! ## The term formers at propositionally equal types -/

/-- `⟦p⟧` at types equal to the source and target of `p`. -/
def popAt (p : S.POp) {A B : VTy S.Base} (hA : ofTy (S.psrc p) = A) (hB : ofTy (S.ptrg p) = B) :
    I.vt A ⟶ I.vt B :=
  cast (by subst hA; subst hB; rfl) (I.pop p)

/-- `⟦f⟧_d` at types equal to the source and target of `f`. -/
def eopDAt (f : S.EOp) {A B : VTy S.Base} (hA : ofTy (S.esrc f) = A) (hB : ofTy (S.etrg f) = B) :
    I.vt A ⟶ M.hom M.I (M.cop (I.vt B) M.I) :=
  cast (by subst hA; subst hB; rfl) (I.eopD f)

/-- `⟦f⟧_l` at types equal to the source and target of `f`. -/
def eopLAt (f : S.EOp) {A B : VTy S.Base} (hA : ofTy (S.esrc f) = A) (hB : ofTy (S.etrg f) = B) :
    I.vt A ⟶ M.hom (M.pow (I.vt B) M.R) M.R :=
  cast (by subst hA; subst hB; rfl) (I.eopL f)

/-- The copower structure of a computation type equal to a returner type. -/
def retAt {R : RTy S.Base} {P : CTy S.Base} (h : R.toC = P) :
    Model.Copow M.toModel M.I (I.vt R.car) (I.ct P) :=
  cast (by subst h; rfl) (I.ret R)

/-- The power structure of a computation type equal to a label type. -/
def labAt {L : LTy S.Base} {P : CTy S.Base} (h : L.toC = P) :
    Model.Copow M.toModel.dual M.R (I.vt L.car) (I.ct P) :=
  cast (by subst h; rfl) (I.lab L)

/-- `it(t)` at computation types equal to returner types. -/
def itAt {S₁ S₂ : RTy S.Base} {P₁ P₂ : CTy S.Base} (h₁ : S₁.toC = P₁) (h₂ : S₂.toC = P₂) {Γ : V}
    (t : Γ ⟶ M.hom (I.ct P₁) (M.coprod (I.ct P₂) (I.ct P₁))) : Γ ⟶ M.hom (I.ct P₁) (I.ct P₂) :=
  Model.it M.itD (I.retAt h₁) (I.retAt h₂) t

/-- `fx(t)` at computation types equal to label types. -/
def fxAt {L L' : LTy S.Base} {P Q : CTy S.Base} (hL : L.toC = P) (hM : L'.toC = Q) {Γ : V}
    (t : Γ ⟶ M.hom (M.prod (I.ct P) (I.ct Q)) (I.ct Q)) : Γ ⟶ M.hom (I.ct P) (I.ct Q) :=
  Model.it (M := M.toModel.dual) M.itL (I.labAt hM) (I.labAt hL) t

end Interp

end EEC

end SSA
