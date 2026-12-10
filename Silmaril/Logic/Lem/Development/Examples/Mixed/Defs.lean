module

public import Silmaril.Logic.Lem.Development.Coverage.Defs
public import Silmaril.Logic.Lem.Development.Examples.Defs

/-! # Two primitive installations separated by a Boolean function definition -/

@[expose] public section

namespace Silmaril.Logic.Lem.Development.Examples.Mixed

open Core Open
open Elaboration (Extension)

/-- Allow every table for A.input. At the private installation, require
the generic interpretation of the entire extended world on its chosen carriers. -/
def policy : InstallPolicy :=
  fun {w} p => if (p.names ["A", "input"]).isSome then ⟨Set.univ, ∅⟩ else standard (w.install p)

def first := (Extension.install base input rfl).comp addition

abbrev last := env.world.install auxiliary

def path : Extension base last := first.comp (.install _ auxiliary rfl)

def rejected (I : TypeModel) := Directives.Inline.extend (Elaboration.define body)
  (join (generic base I) (@table I false))

end Silmaril.Logic.Lem.Development.Examples.Mixed
