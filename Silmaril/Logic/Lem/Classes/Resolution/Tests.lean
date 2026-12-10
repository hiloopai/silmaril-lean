module

import Silmaril.Logic.Lem.Classes.Resolution.Thms
meta import Silmaril.Logic.Lem.Classes.Resolution.Defs

/-! # Instance selection is relative to the table, including declaration order -/

namespace Silmaril.Logic.Lem.Classes
open Core

private def cmp : Ty 1 := .arr (.param 0) (.arr (.param 0) .bool)
private def eqC : Class := ⟨["Basic_classes", "Eq"], [("=", cmp), ("<>", cmp)], false⟩
private def other : Class := { eqC with path := ["Other", "Eq"] }

private abbrev F : Fragment := ⟨fun _ => String⟩

private def mk (name : String) (r : Profile) : Option (Entry F) :=
  if h : r.Valid then some ⟨r, h, name⟩ else none

private def basic (name : String) := mk name ⟨eqC, ⟨⟨0, .bool⟩, []⟩, false⟩
private def defaultEq := mk "default" ⟨eqC, ⟨⟨1, .param 0⟩, []⟩, true⟩
private def listEq (premise : Class) :=
  mk "list" ⟨eqC, ⟨⟨1, .list (.param 0)⟩, [⟨premise, 0⟩]⟩, false⟩
private def cycle := mk "cycle" ⟨eqC, ⟨⟨1, .param 0⟩, [⟨eqC, 0⟩]⟩, true⟩

private def trace {g : Goal 1} : Evidence F g → List String
  | .need _ => ["parameter"]
  | .use r _ _ xs => r.factory :: (List.ofFn fun i => trace (xs i)).flatten

private def run (entries : List (Option (Entry F))) (t : Ty 1) : List String :=
  match entries.mapM id with
  | none => ["invalid"]
  | some rs =>
    match resolve rs 8 ⟨eqC, t⟩ with
    | .found p => trace p
    | .missing => ["missing"]
    | .exhausted => ["exhausted"]

#guard run [listEq eqC, basic "bool", defaultEq] (.list (.list .bool)) == ["list", "list", "bool"]
#guard run [basic "new", basic "old"] .bool == ["new"]
#guard run [defaultEq, basic "bool"] .bool == ["default"]
#guard run [defaultEq] (.param 0) == ["parameter"]
#guard run [listEq other, basic "bool", defaultEq] (.list .bool) == ["default"]
#guard run [listEq other, defaultEq] (.list (.param 0)) == ["list", "parameter"]
#guard run [listEq other, basic "bool"] (.list .bool) == ["missing"]
#guard run [cycle, basic "bool"] .bool == ["exhausted"]

/-- Retain even nested choices when moving every factory to a
different signature location. A nonviable newer head stays skipped. -/
private def transported : Option (List String × List String) := do
  let rs ← [listEq other, listEq eqC, basic "bool", defaultEq].mapM id
  let g : Goal 1 := ⟨eqC, .list (.list .bool)⟩
  let f : Hom F F := fun _ x => "Imported." ++ x
  let .found prior := resolve rs 8 g | none
  let .found after := resolve (rs.map (Entry.map f)) 8 g | none
  return (trace (prior.map f), trace after)

#guard transported == some (["Imported.list", "Imported.list", "Imported.bool"],
  ["Imported.list", "Imported.list", "Imported.bool"])

private def warning (old : Option (Entry F)) : Option (Option String) := do
  let entry ← basic "new"
  let (_, previous) ← register [← old] 8 entry
  return previous.map (·.factory)

#guard warning (basic "old") == some (some "old")
#guard warning defaultEq == some none

private def legal (s : Core.Scheme) (fallback := false) : Bool :=
  decide (Profile.Valid ⟨eqC, ⟨s, []⟩, fallback⟩)

#guard legal ⟨2, .prod (.param 1) (.param 0)⟩
#guard !legal ⟨1, .prod (.param 0) (.param 0)⟩
#guard !legal ⟨2, .list (.param 0)⟩
#guard !legal ⟨0, .list .bool⟩
#guard !legal ⟨1, .param 0⟩
#guard !legal ⟨0, .bool⟩ true

end Silmaril.Logic.Lem.Classes
