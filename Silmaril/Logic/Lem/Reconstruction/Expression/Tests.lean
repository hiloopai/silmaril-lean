module

import Silmaril.Logic.Lem.Reconstruction.Expression.Linked
import Silmaril.Logic.Lem.Reconstruction.Examples.Thms
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # A located imported reference before and after linking -/

namespace Silmaril.Logic.Lem.Reconstruction.Expression.Tests
open Core Elaboration Examples
open scoped Shallow

private theorem resolves : opened.visible.Resolves (components path) key :=
  .child (m := first.finalScope.exports) rfl (by lem_rfl) (.value (by lem_rfl))

-- Typing uses just the published scheme, before any definition is supplied.
example : Typed (fun k s => k = key ∧ s = sig.scheme) opened.visible [] (ordinary []) [] Fin.elim0 src.val .bool :=
  .global (s := sig.scheme) Fin.elim0 rfl resolves ⟨rfl, rfl⟩

private def imported : Tree world.lookup opened.visible [] (ordinary []) [] Fin.elim0 src.val .bool :=
  Tree.global (ps := []) (ls := []) (get := world.lookup) (Γ := Fin.elim0) (p := path) flag rfl resolves (by lem_rfl)

example : (imported.emit noForms).erase = .global flag := rfl

example : (batch (imported.emit noForms).erase).chain.sources? = some [lib, client] :=
  ((batch (.global flag)).sources expected).1

local instance : TypeModel := .unit

-- A signature cannot determine truth. The second model drops the
-- defining equation of Dep.flag but preserves the built-in operations.
private def alternative : Model world.frag :=
  World.initial.model.sum (fun _ c => match c with | .fresh => fun _ => false)

example : imported.denote world.model Fin.elim0 noForms (fun i => i.elim0) = true := by lem_rfl
example : imported.denote alternative Fin.elim0 noForms (fun i => i.elim0) = false := by lem_rfl

end Silmaril.Logic.Lem.Reconstruction.Expression.Tests
