module

import all Silmaril.Logic.Lem.CrossTarget.Order.Export
import all Silmaril.Logic.Lem.CrossTarget.Replay.Defs
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.CrossTarget.Replay.Defs
meta import Silmaril.Logic.Lem.CrossTarget.Order.Export
meta import Lean.Util.CollectAxioms

/-! # Distinguish dictionary order at a real Lem definition and consumer -/

namespace Silmaril.Logic.Lem.CrossTarget.Order.Tests
open Core Classes
open scoped Shallow
set_option maxRecDepth 60000

private def files := lem_files% [
  "check.lem" => "class (Flag 'a) val flag : 'a -> bool end
let select x y = if flag x then flag y else true
instance (Flag bool) let flag x = true end
instance forall 'a. (Flag (list 'a)) let flag x = false end
let client = select true [false]"]

private def flag : Class := ⟨["Check", "Flag"], [("flag", .arr (.param 0) .bool)], false⟩
private def publicType : Qualified :=
  ⟨⟨2, .arr (.param 1) (.arr (.param 0) .bool)⟩, [⟨flag, 0⟩, ⟨flag, 1⟩]⟩

private def h := Spine.standard (lem_standard% files .hol)
private def i := Spine.standard (lem_standard% files .isabelle)

private def consume {t ss} (d : Spine t ss) : Option (List Nat × List Nat × Bool × Bool × Bool) := do
  let shape := TupleShape.ofClear publicType.plain.body rfl
  let e ← export? d.world d.finalInventory.context (Elaboration.publicNames d.development.exports)
    ["Check", "select"] publicType shape
  let a := e.alignment
  letI := d.world.types
  do
    let f := e.body.value d.world.runtime (fun _ => ⟨Bool, false⟩)
    let no := ((fun _ : Bool => false), true)
    let yes := ((fun _ : Bool => true), true)
    let client ← Classes.Link.qualified? d.world ["Check", "client"] ⟨⟨0, .bool⟩, []⟩
    return (List.ofFn fun j => (a.params j).val, List.ofFn fun j => (a.slots j).val,
      f no yes true false, f yes no true false, d.world.runtime _ client.val Fin.elim0)

private theorem hol : consume h = some ([1,0], [1,0], false, true, false) := by lem_rfl
private theorem isa : consume i = some ([1,0], [1,0], false, true, false) := by lem_rfl

open Library.Collections in
private def profile (external : Bool) : Qualified :=
  let first : Fin 5 := if external then 3 else 0
  let second : Fin 5 := if external then 1 else 2
  let k := Ty.param first
  let v := Ty.param (if external then 2 else 1 : Fin 5)
  let x := Ty.param second
  let y := Ty.param (if external then 0 else 3 : Fin 5)
  let cmp := Ty.arr (set (.prod k v)) (.arr (set (.prod x y)) (.param 4))
  let body := Ty.arr cmp (.arr (mapTy k v) (.arr (mapTy x y) (.param 4)))
  let sets := [0, 1, 2, 3].map fun j : Fin 5 => Requirement.mk (Adapter.emptyClass setType) j
  let maps := (if external then [second, first] else [first, second]).map fun j =>
    Requirement.mk (Adapter.emptyClass mapKeyType) j
  ⟨⟨5, body⟩, sets ++ maps⟩

private def orders {q p} (a : Alignment q p) : List Nat × List Nat :=
  (List.ofFn fun i => (a.params i).val, List.ofFn fun i => (a.slots i).val)

private theorem map_order :
    (infer? (profile false) (profile true)).map orders = some ([3,2,1,0,4], [3,2,1,0,5,4]) := by lem_rfl

/-- All six have the same Boolean carrier. A key constraint on a value
parameter, an omitted or duplicated slot, or a collapsed variable must fail. -/
private def bad (ps : List (Fin 5)) : Qualified :=
  ⟨(profile true).plain, (profile true).needs.take 4 ++
    ps.map fun j => ⟨Adapter.emptyClass Library.Collections.mapKeyType, j⟩⟩

private theorem refused :
    ([bad [0,3], bad [1], bad [1,1]].all fun p => (infer? (profile false) p).isNone) &&
      (check publicType publicType (fun _ => (0 : Fin 2))).isNone := by lem_rfl

run_elab do
  for name in [``hol, ``isa, ``map_order, ``refused, ``Alignment.eval_wrapper, ``Alignment.eval_call,
      ``Alignment.arguments_at, ``Alignment.denotes, ``export?] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.CrossTarget.Order.Tests
