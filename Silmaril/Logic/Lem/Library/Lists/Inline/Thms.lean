module

public import Silmaril.Logic.Lem.Library.Lists.Inline.Defs
public import Silmaril.Logic.Lem.Library.Lists.Equality.Thms
public import Silmaril.Logic.Lem.Library.Lists.Equations.Thms
public import Silmaril.Logic.Lem.Directives.Linker.Targets
import Silmaril.Proofs.Logic.Lem.Library.Lists.Inline

/-! # Discharge a non-identical inline in the directive linker's model -/

public section
namespace Silmaril.Logic.Lem.Library.Lists.Inline
open Core Elaboration
open Directives.Linker (Same Verified)

variable {α : Type} {n : Nat} {a : Ty n}

/-- Comparing a list to [] does not require a lawful element dictionary
if list equality is the ordinary lift of that dictionary. -/
theorem empty_test (eq : α → α → Bool) (xs : List α) :
    Classes.Examples.listEqualBy eq xs [] = true ↔ xs = [] := by
  cases xs <;> simp [Classes.Examples.listEqualBy]

theorem ReverseSteps.involutive {g ap : List α → List α → List α} {rev : List α → List α}
    (h : ReverseSteps g ap rev) : Function.Involutive rev := by
  intro xs
  simp [h.reverse, Equations.reverse_eq g h.nil h.cons]

/-- The replacement preserves the entire polymorphic interpretation.
Use Same.isabelle or Same.hol with the appropriate target representation. -/
theorem Evidence.same {w : Frame} {g u : Closed w.frag a} (h : Evidence w g u) :
    Same w u g :=
  Proofs.same h

theorem Evidence.after {w v : World} {g u : Closed w.frag a} (h : Evidence w.frame g u)
    (f : Extension w v) : Same v.frame (u.map f.hom) (g.map f.hom) :=
  h.same.map f

/-- Package the *actual checked RHS* and original saved body for the
existing directive installer. Evidence must concern those exact terms. -/
@[expose] def verified {w : World} {ns : Namespace} {k : Key} {e : Surface.Expr} (sig : Signature)
    (rhs : Checked w ns sig.params [] Fin.elim0 e.val sig.result)
    (g : SavedBody w.runtime w.lookup k) (ty : g.scheme = sig.scheme)
    (h : Evidence w.frame (cast (congrArg (Body w.frag) ty) g.term) rhs.term) :
    Verified w ns k e := by
  rcases g with ⟨_, sym, found, old, agrees⟩
  cases ty
  exact ⟨sig, rhs, sym, found, funext fun δ => (h.same δ _).trans (agrees δ).symm⟩

end Silmaril.Logic.Lem.Library.Lists.Inline
