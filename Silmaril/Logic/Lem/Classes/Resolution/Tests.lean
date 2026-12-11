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

-- Substitution and decoding can produce extensionally equal nominal
-- arguments which differ as functions, even at an empty profile.
private def ordering := TypeCtor.mk ["Basic_classes"] "ordering" 0 0
private def declared : Ty 0 := .named ordering Fin.elim0 Fin.elim0
private def decoded : Ty 0 := .named ordering (fun _ => 0) (fun _ => .bool)
private def sized (a : Ty 0) (k : Nat) : Ty 0 :=
  .named ⟨["Test"], "box", 1, 1⟩ (fun _ => k) (fun _ => a)
private def comparing (a : Ty 0) : Class :=
  ⟨["Basic_classes", "Ord"], [("compare", .arr (.param 0) (.arr (.param 0) (a.subst Fin.elim0)))], false⟩

example : decide (Goal.mk eqC declared = Goal.mk eqC decoded) = true := rfl
example : decide (Goal.mk (comparing declared) (sized declared 3) =
    Goal.mk (comparing decoded) (sized decoded 3)) = true := rfl
example : decide (Goal.mk eqC (sized declared 3) = Goal.mk eqC (sized decoded 4)) = false := rfl
example : decide (Goal.mk eqC declared = Goal.mk other decoded) = false := rfl
example : decide (comparing declared = { comparing decoded with isInline := true }) = false := rfl

private def eqOrdering := mk "ordering" ⟨eqC, ⟨⟨0, declared⟩, []⟩, false⟩

example : run [eqOrdering, defaultEq] (decoded.subst Fin.elim0) = ["ordering"] := by decide +kernel
example : run [listEq eqC, eqOrdering, defaultEq] (.list (decoded.subst Fin.elim0)) =
    ["list", "ordering"] := by decide +kernel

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

/-- Different tuple arities must not create a spurious warning or
hide an older candidate of the correct arity. -/
private def tupleWarning (includeOld : Bool) : Option (Option String) := do
  let pair ← mk "pair" ⟨eqC, ⟨⟨2, .prod (.param 0) (.param 1)⟩, []⟩, false⟩
  let p : Profile := ⟨eqC, ⟨⟨3, .prod (.param 0) (.prod (.param 1) (.param 2))⟩, []⟩, false⟩
  let ts ← if includeOld then (mk "older triple" p).map List.singleton else some []
  let entry ← mk "triple" p
  let (rs, previous) ← register (pair :: ts) 8 entry
  guard (rs.length == ts.length + 2)
  return previous.map (·.factory)

#guard tupleWarning false == some none
#guard tupleWarning true == some (some "older triple")

private def legal (s : Core.Scheme) (fallback := false) : Bool :=
  decide (Profile.Valid ⟨eqC, ⟨s, []⟩, fallback⟩)

#guard legal ⟨2, .prod (.param 1) (.param 0)⟩
#guard !legal ⟨1, .prod (.param 0) (.param 0)⟩
#guard !legal ⟨2, .list (.param 0)⟩
#guard !legal ⟨0, .list .bool⟩
#guard !legal ⟨1, .param 0⟩
#guard !legal ⟨0, .bool⟩ true

end Silmaril.Logic.Lem.Classes
