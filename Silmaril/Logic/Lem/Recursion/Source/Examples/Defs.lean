module

public import Silmaril.Logic.Lem.Elaboration.Defs
public import Silmaril.Logic.Lem.Recursion.Source.Hooks

/-! # A recursive list function and a client in Lem source syntax -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion.Source.Examples

def sources : Elaboration.Sources := [("all.lem", "val all_true : list bool -> bool
let rec all_true [] = true
    and all_true (h :: t) = if h then all_true t else false
assert p : all_true [true; false]")]

def Occurrence (fs : List Surface.File) : Prop :=
  ∃ ts bs, Elaboration.InSources fs ["All"] (.value (.recursive ts bs)) ∧
    Elaboration.selected .hol ts = true

def linked := Elaboration.linkSourcesWith (policy .hol) Core.TypeModel.unit (hooks .hol _) sources

end Silmaril.Logic.Lem.Recursion.Source.Examples
