module

public import Silmaril.Logic.Lem.Directives.Linker.Carriers.Expansion.Thms
public import Silmaril.Logic.Lem.ToIsabelle.Comparison
public import Silmaril.Logic.HOL4.FromLem.Family.Thms

/-! # Prover targets of equations with selected type substitutions -/

public section
namespace Silmaril.Logic.Lem.Directives.Linker.Carriers.Expansion
open Core
variable {n d : Nat} {Γ Δ : Ctx n d} {a : Ty n} {F : Fragment} {r : Table} {D : TypeModel}
  (ok : Agrees r D) (M : @Model D F) (δ : TyEnv n) (h : Context r Γ Δ) (p q : Term F Γ a)

/-- The independent target represents the expanded primitive instances.
The right-hand side uses the original nominal types and terms. -/
theorem hol {N : HOLLight.Model (Lem.ToHOL.Equation.layout (term r h p) (term r h q)).sig}
    (R : Lem.ToHOL.Representation (Lem.ToHOL.Equation.binding (term r h p) (term r h q)) (model ok M) δ N) :
    (Institution.Metatheory.HOL.room (Lem.ToHOL.Equation.layout (term r h p) (term r h q)).sign).Sat
      (.mk N) (Lem.ToHOL.Equation.sequent (term r h p) (term r h q)) ↔
      ∀ ρ, p.eval M δ ρ = q.eval M δ ρ :=
  R.compiled_equation_iff.trans (equation ok M δ h)

theorem isabelle
    (N : ((Isabelle.rooms Isabelle.HOL.axioms).obj (ToIsabelle.pairFrame (term r h p) (term r h q)).sig).Mod)
    (R : Lem.ToHOL.Representation (ToIsabelle.pairFrame (term r h p) (term r h q)).binding
      (model ok M) δ N.obj.as.object) :
    Isabelle.Pure.Valid N.obj.as ((ToIsabelle.fits_left (term r h p) (term r h q)).equation
      (ToIsabelle.fits_right (term r h p) (term r h q))) ↔ ∀ ρ, p.eval M δ ρ = q.eval M δ ρ :=
  (ToIsabelle.represented_equation _ _ _ _ N R).trans (equation ok M δ h)

open HOL4.FromLem

/-- Validity in the induced HOL4 family agrees with source validity
at all type assignments. -/
theorem hol4 (V : Family.Supply) (b : Term F Γ .bool) :
    Family.family.holds ⟨D, model ok M⟩ (Family.sentence V (term r h b).close) ↔ b.close.holds ⟨D, M⟩ :=
  (Family.sat_iff V _ _).trans (holds ok M h b)

end Silmaril.Logic.Lem.Directives.Linker.Carriers.Expansion
