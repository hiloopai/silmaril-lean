module

import Silmaril.Logic.Lem.Reconstruction.Expression.Binding.Thms
import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Thms

/-! # Retaining written lambdas and annotations inside a binding -/

namespace Silmaril.Logic.Lem.Reconstruction.Expression.Binding.Tests
open Core Elaboration

private def path (x : String) : Surface.Path := ⟨⟨default, x⟩, []⟩
private def param (x : String) : Surface.Pattern := ⟨default, .app (path x) []⟩
private def ty : Surface.Ty := ⟨default, .app (path "bool") []⟩
private def y : Surface.Expr := ⟨default, .ident (path "y")⟩
private def lam : Surface.Expr := ⟨default, .lambda [param "y"] y⟩
private def binding : Surface.Binding Surface.Expr :=
  ⟨.function (path "f").root [param "x", param "y"], none, lam⟩

private def inspect (b : Surface.Binding Surface.Expr) {a : Ty 0}
    (u : Term World.initial.frag Fin.elim0 a) : Option (List String × Ty 0) :=
  match h : bindingRhs b with
  | none => none
  | some (_, rhs) =>
    match Read.ordinary? World.initial (.mk [] [] []) (ps := []) [] Fin.elim0 rhs.val u with
    | none => none
    | some r =>
      let v := focus (ps := []) ordinary_exposes b h r.val
      some (v.body.locals, v.body.type)

private def result : Surface.Binding Surface.Expr :=
  ⟨.function (path "f").root [param "y"], some ty, ⟨default, .typed y ty⟩⟩

example : inspect binding (.lam (a := .bool) (.lam (a := .bool) (.lam (a := .bool) (.var 0)))) =
    some (["y", "x"], .arr .bool .bool) := rfl

example : inspect binding (.lam (a := .bool) (.lam (a := .bool) (.lam (a := .bool) (.var 1)))) =
    none := rfl

example : inspect result (.lam (a := .bool) (.var 0)) = some (["y"], .bool) := rfl

end Silmaril.Logic.Lem.Reconstruction.Expression.Binding.Tests
