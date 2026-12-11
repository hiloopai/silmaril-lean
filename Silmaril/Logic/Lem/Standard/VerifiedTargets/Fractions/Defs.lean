module

public import Silmaril.Logic.Lem.Library.Numbers.Fields.Fractions
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Imports
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # The retained signed fraction in the pinned numeric link -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Fractions

open Library.Numbers
open Rational.Examples (imported ref scheme)
open scoped Shallow

abbrev key : Elaboration.Key := ["Num", "rationalFromFrac"]

variable (p : Library.Numbers.Profile) (z : p.choice Rat)

abbrev world := (imported p z).development.world
abbrev history := (imported p z).development.files.extension

def sites := (imported p z).development.files.jobs.filter foreignSite

def occurrence : Core.Ref (world p z).frag 0 := ⟨scheme, (ref p z).symbol, Fin.elim0⟩

def term := Core.Term.global (Γ := (Fin.elim0 : Core.Ctx 0 0)) (occurrence p z)

theorem canonical : (ref p z).key = key := by cases p <;> lem_rfl

theorem selected : retainSites (sites p z) key = true := by cases p <;> lem_rfl

theorem retained : unfoldTerm (history p z) (retainSites (sites p z)) (term p z) = term p z := by
  cases p <;> lem_rfl

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Fractions
