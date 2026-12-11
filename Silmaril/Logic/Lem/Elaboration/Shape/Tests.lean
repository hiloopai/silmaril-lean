module

import Silmaril.Logic.Lem.Elaboration.Shape.Thms

/-! # Re-exports, discharging a specification, and equal-carrier shadowing -/

namespace Silmaril.Logic.Lem.Elaboration.Shape
open Core (Ty)

private def pair3 : Ty 0 := .prod .bool (.prod .nat .bool)
private def sig : Signature := ⟨[], pair3⟩
private def flat : Scheme sig.scheme := ⟨TupleShape.tuple [.bool, .nat, .bool],
  by decide +kernel, by rw [TupleShape.lower_tuple]; rfl⟩
private def nested : Scheme sig.scheme := ⟨pair3, rfl, rfl⟩

private def start : Scope := {path := ["A"], visible := .mk [] [] []}
private def k : Key := ["A", "x"]
private def waiting := start.specify "x" (some "other") sig none (some ⟨_, flat⟩)
private def ready := waiting.bind "x"
private def client : Scope := {path := ["B"], visible := .mk [] [] [("A", ready.exports)]}
private def reexport := client.install {aliases := [("alias", k)]} (.modules .includeOnly [])

example : ready.exports.values.lookup "other" = some k := by decide +kernel
example : reexport.exports.values.lookup "alias" = some k := by decide +kernel
example : reexport.exports.schemeKey k sig.scheme = some flat := by decide +kernel
example : (ready.bind "x").visible.schemeKey k sig.scheme = none := by decide +kernel
example : (waiting.specify "x" none sig).promisedKey "x" = none :=
  waiting.specify_promisedKey "x" none sig none none

private def change : Publication := {values := ["x"], schemeKeys := [("x", ⟨_, nested⟩)]}
example : change.validKeys waiting = false := by decide +kernel
example : change.validKeys start = true := by decide +kernel
example : (start.install change (.modules .includeOnly [])).exports.schemeKey k sig.scheme = some nested :=
  by decide +kernel

-- Reordering type parameters invalidates the whole association.
private def mono : Core.Scheme := ⟨2, .arr (.param 0) (.param 1)⟩
private def swap : Core.Scheme := ⟨2, .arr (.param 1) (.param 0)⟩
example : (Binding.mk mono (TupleShape.ofClear _ rfl)).at? swap = none := by decide +kernel

private def locals := ((Locals.empty Fin.elim0).push pair3 (some flat)).push pair3 none
example : locals.get 0 = none := rfl
example : locals.get 1 = some flat := rfl

end Silmaril.Logic.Lem.Elaboration.Shape
