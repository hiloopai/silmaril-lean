module

public import Silmaril.Logic.Lem.ToIsabelle.Basic.Functions.Thms
public import Silmaril.Logic.Lem.ToIsabelle.Basic.Inline.Thms
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # A slot-free translation of the linked function comparator -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Basic.Functions

open Core
open scoped Shallow

variable {D : TypeModel} (b : (T : TypeModel) → Elaboration.Basis T)
  (q : @Sugar.Full D _ (b D).reference)
attribute [local irreducible] linked

abbrev nativeLayout := Inline.layout (world b q).symbolEq (cmp b q).symbol arrow (target b q)
abbrev nativeBinding := Inline.binding (world b q).symbolEq (cmp b q).symbol arrow (target b q)
def nativeTerm := Inline.checked (world b q).symbolEq (cmp b q).symbol arrow (target b q)

private def abstracted :
    Term (world b q).frag (Ctx.push (Fin.elim0 : Ctx 2 0) (Library.Basic.cmpTy arrow)) scheme.body :=
  .lam (.lam (.app (.app (.var 2) (.lam (.app (.var 2) (.var 0)))) (.lam (.app (.var 1) (.var 0)))))

private theorem abstracted_eq :
    Inline.body (world b q).symbolEq (cmp b q).symbol arrow (target b q) = abstracted b q := by
  rw [syntax_eq]; lem_rfl

theorem noSlots : (nativeBinding b q).refs = [] := congrArg Lem.ToHOL.refs (abstracted_eq b q)

/-- The consequent of HOL.thy's ext, with two outer object lambdas. -/
def nativeSyntax (X : List (Ty 2)) : HOLLight.Tm :=
  let a := ty X (.param 0)
  let z := ty X (.param 1)
  .lam (.arr a z) (.lam (.arr a z)
    (.equal (.arr a z) (.lam a (.app (.bvar 2) (.bvar 0))) (.lam a (.app (.bvar 1) (.bvar 0)))))

private theorem opened (X : List (Ty 2)) :
    (Lem.ToHOL.emit X (fun k _ => k) 1 0 (abstracted b q)).open (.const (.eq (ty X arrow))) =
      nativeSyntax X := rfl

theorem emitted_native : (nativeTerm b q).term = nativeSyntax (nativeLayout b q).types :=
  let X := (nativeLayout b q).types
  (congrArg (fun u => (Lem.ToHOL.emit X (fun k _ => k) 1 0 u).open (.const (.eq (ty X arrow))))
    (abstracted_eq b q)).trans (opened b q X)

private theorem target_value (δ : TyEnv 2) (xs : @Env _ _ (world b q).types δ Fin.elim0) :
    letI := (world b q).types
    (target b q).eval (world b q).runtime δ xs = (coincides b q).apply δ :=
  letI := (world b q).types
  (congrArg (fun u => Term.eval (world b q).runtime δ u xs) (syntax_eq b q)).trans (apply_eq b q δ).symm

universe u

/-- Ground carrier bijections suffice. There are no user constant equations. -/
theorem native_value {δ : TyEnv 2} {N : HOLLight.Model.{u} (nativeLayout b q).sig}
    (e : Lem.ToHOL.AtomEquiv (world b q).types (nativeLayout b q) δ N)
    (ρ : HOLLight.TypeValuation.{u}) (ν : HOLLight.FreeEnv N ρ) :
    (nativeTerm b q).denote N ρ ν .empty =
      e.encode ρ scheme.body (Inline.covers (world b q).symbolEq (cmp b q).symbol arrow (target b q))
        ((coincides b q).apply δ) := by
  let R := Lem.ToHOL.Representation.ofAtoms (nativeBinding b q) (world b q).runtime e
    (fun _ _ _ hr => by rw [noSlots] at hr; simp at hr)
  exact (Inline.denote (realized b q) (found b q) _ arrow _ R ρ ν).trans (congrArg _ (target_value b q δ _))

end Silmaril.Logic.Lem.ToIsabelle.Basic.Functions
