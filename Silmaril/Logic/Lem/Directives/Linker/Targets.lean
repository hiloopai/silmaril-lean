module

public import Silmaril.Logic.Lem.Directives.Linker.Thms
public import Silmaril.Logic.Lem.ToIsabelle.Comparison
public import Silmaril.Logic.HOL4.FromLem.Family.Thms

/-! # Target validity of the linker's open equations -/

public section
namespace Silmaril.Logic.Lem.Directives.Linker
open Core Elaboration
variable {w : Frame} {n d : Nat} {Γ : Ctx n d} {a : Ty n} {p q : Term w.frag Γ a}

/-- The common HOL layout names occurrences on both sides of the equation.
Independent target models need the primitive and carrier representation. -/
theorem Same.hol (h : Same w p q) (δ : TyEnv n)
    {N : HOLLight.Model (Lem.ToHOL.Equation.layout p q).sig}
    (R : Lem.ToHOL.Representation (Lem.ToHOL.Equation.binding p q) w.runtime δ N) :
    (Institution.Metatheory.HOL.room (Lem.ToHOL.Equation.layout p q).sign).Sat
      (.mk N) (Lem.ToHOL.Equation.sequent p q) :=
  R.compiled_equation_iff.mpr (h δ)

theorem Same.isabelle (h : Same w p q) (δ : TyEnv n)
    (N : ((Isabelle.rooms Isabelle.HOL.axioms).obj (ToIsabelle.pairFrame p q).sig).Mod)
    (R : Lem.ToHOL.Representation (ToIsabelle.pairFrame p q).binding w.runtime δ N.obj.as.object) :
    Isabelle.Pure.Valid N.obj.as ((ToIsabelle.fits_left p q).equation (ToIsabelle.fits_right p q)) :=
  (ToIsabelle.represented_equation p q w.runtime δ N R).mpr (h δ)

open HOL4.FromLem

theorem Same.hol4 {x y : Term w.frag Γ .bool} (h : Same w x y) (V : Family.Supply) :
    Family.family.holds ⟨w.types, w.runtime⟩ (Family.sentence V x.close) ↔
      Family.family.holds ⟨w.types, w.runtime⟩ (Family.sentence V y.close) := by
  rw [Family.sat_iff, Family.sat_iff]
  exact ⟨fun hx δ ρ => (h δ ρ).symm.trans (hx δ ρ), fun hy δ ρ => (h δ ρ).trans (hy δ ρ)⟩

end Silmaril.Logic.Lem.Directives.Linker
