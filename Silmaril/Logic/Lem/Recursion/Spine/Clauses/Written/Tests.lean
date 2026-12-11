module

import Silmaril.Logic.Lem.Recursion.Spine.Clauses.Written.Read
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # A list parameter after a flag and competing cons clauses -/

namespace Silmaril.Logic.Lem.Recursion.Spine.Clauses.Written.Tests
open Core Elaboration
open scoped Shallow
set_option maxRecDepth 60000
set_option Elab.async false

private def input := lem_files% ["walk.lem" => "
val seen : bool -> list bool -> bool
let rec seen flag (true :: xs) = flag
    and seen flag [] = false
    and seen flag (x :: xs) = seen flag xs
val drop_all : forall 'a. bool -> list 'a -> bool
let rec drop_all flag (x :: xs) = drop_all flag xs
    and drop_all flag [] = true"]

private def linked (isa : Bool) :=
  input.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl)

private def check (isa : Bool) : Check (List Nat × List Bool) := do
  let b := (linked isa).development
  let p := (linked isa).prepared
  let R := bundle p (.refl _) p.hooks
  let counts := (CrossTarget.Scheduled.sites b.files).filterMap fun a =>
    if (R.install (a.through.rules_eq.symm.trans b.files.extension.rules_eq)
        (a.through.types_eq.symm.trans b.files.extension.types_eq) a.install).isSome then
      some (Reconstruction.Whole.operands a.decl.val).length
    else none
  let some f := Shallow.value? b ["Walk", "seen"] ⟨0, .arr .bool (.arr (.list .bool) .bool)⟩
    | reject default "missing seen"
  let g : Bool → List Bool → Bool := f.apply Fin.elim0
  return (counts, [g true [], g true [false], g true [false, true], g false [true]])

theorem matched (isa : Bool) : check isa = .ok ([3, 2], [false, false, true, false]) := by
  cases isa <;> lem_rfl

run_elab do
  for name in [``Operand.lowers, ``Reading.bodies_eq, ``Reading.unique, ``Reading.targets_iff,
      ``Reading.runtime, ``Reading.valid, ``Reading.meets, ``Recursion.Clauses.Written.Three.meets, ``bundle, ``matched] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Recursion.Spine.Clauses.Written.Tests
