module

import Silmaril.Logic.Lem.Elaboration.World.Thms
import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs
meta import Lean.Util.CollectAxioms

/-! # Typed comparisons through pattern, collection and logical inclusions -/

namespace Silmaril.Logic.Lem.Elaboration
open Core
open Directives.Linker (compareBodies compareBodiesWith)

-- A standard lowering of list patterns uses unnamed matching operators.
-- Compare the actual saved term after adding a later declaration and file.
private def portable (t : Surface.Target) : Bool := Id.run do
  let .ok d := Standard.linkSources t [("test.lem", "
    val absent : list bool -> bool
    let absent xs = match xs with [] -> true | _ -> false end
    let one = [true]")] | return false
  let .ok e := Standard.linkAfter d [("use.lem", "open import Test assert p : absent []")]
    | return false
  let w := e.development.world
  let some b := w.bodyAt ["Test", "absent"] | return false
  return (compareBodiesWith w.symbolEq b.term b.term).isSome &&
    (compareBodies b.term b.term).isNone && e.development.claims.map Claim.run == [true]

#guard portable .hol && portable .isabelle

private abbrev D := TypeModel.unit.bind Sugar.Sets.head Sugar.Sets.meaning
private noncomputable def tests := Pattern.Linker.rules .hol D
private noncomputable def sugar := Sugar.Adapter.logicalRules .hol (Sugar.Sets.realizes_bind TypeModel.unit)
private noncomputable def world := World.start (tests.union sugar rfl) D

private def listTest : Scheme := ⟨1, .arr (.list (.param 0)) .bool⟩

private noncomputable def test (c : Pattern.Primitives.Sym listTest) : world.frag.Const listTest :=
  .inr (.inl ⟨c, rfl⟩)

private noncomputable def copied : world.frag.Const listTest := .inr (.inr ⟨.inl (.inl .empty), rfl⟩)

example : (world.symbolEq listTest (test .empty) (test .empty)).isSome := by decide +kernel
example : (world.symbolEq listTest (test .empty) (test .nonempty)).isNone := by decide +kernel
example : (world.symbolEq listTest copied copied).isSome := by decide +kernel
example : (world.symbolEq listTest (test .empty) copied).isNone := by decide +kernel

-- The quantifier is not evaluated. Different type instances of the
-- same symbol are still distinguished by the body verifier.
private def allSig : Scheme := ⟨1, .arr (.arr (.param 0) .bool) .bool⟩
private noncomputable def allSym : world.frag.Const allSig := .inr (.inr ⟨.inr .all, rfl⟩)
private noncomputable def allTrue (ty : Ty 0) : Body world.frag ⟨0, .bool⟩ :=
  .app (.global ⟨allSig, allSym, fun _ => ty⟩) (.lam (.bool true))

example : (compareBodiesWith world.symbolEq (allTrue .nat) (allTrue .nat)).isSome := by decide +kernel
example : (compareBodiesWith world.symbolEq (allTrue .nat) (allTrue .bool)).isNone := by decide +kernel

run_elab do
  for n in [``Indreln.Compile.quantifierEq_iff, ``Pattern.Primitives.symbolEq_iff, ``Sugar.Sets.symbolEq_iff] do
    for a in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "{n} depends on unapproved axiom {a}"

end Silmaril.Logic.Lem.Elaboration
