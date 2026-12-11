module

import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Pattern.Linker.Constraints.Check
import all Silmaril.Logic.Lem.Pattern.Linker.Constraints.Mixed
import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Thms
meta import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Defs
meta import Lean.Util.CollectAxioms

/-! # A later operand determines a local function's grouped domain -/

namespace Silmaril.Logic.Lem.Pattern.Linker.Keys.Local.Tests
open Core Elaboration Reconstruction.Expression.Read
open scoped Shallow
set_option maxRecDepth 48000
set_option Elab.async false

private def files := lem_files% ["gen.lem" => "type triple = bool * bool * bool
type nested = bool * (bool * bool)
type generator = bool * (triple -> bool)
type nested_gen = bool * (nested -> bool)
val first : forall 'a. ('a -> bool) -> list 'a -> bool
let first f xs = match xs with [] -> true | x::_ -> f x end
val twice : forall 'a. ('a -> bool) -> list 'a -> list 'a -> bool
let twice f xs ys = if first f xs then first f ys else false",
  "scope.lem" => "open import Gen
val apply_first : list generator -> triple -> bool
let apply_first gs pick =
  let pick g = match g with (_name, f) -> f pick end in
  first (pick) gs"]

private def d (isa : Bool) := files.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl)
private abbrev triple : Ty 0 := .prod .bool (.prod .bool .bool)
private abbrev gen : Ty 0 := .prod .bool (.arr triple .bool)
private abbrev sig : Elaboration.Signature := ⟨[],.arr (.list gen) (.arr triple .bool)⟩

private def found (isa : Bool) := Combined.public? (d isa) ["Scope", "apply_first"] sig 32
#guard [false, true].all fun b => (found b).isSome
private def recovered (isa : Bool) := (found isa).get (by cases isa <;> lem_rfl)
private abbrev T := Bool × Bool × Bool

private theorem capture (isa tag : Bool) (f : T → Bool) (rest : List (Bool × (T → Bool))) (x : T) :
    Combined.denote (recovered isa) Fin.elim0 ((tag,f) :: rest) x = f x := by
  rw [← Combined.denotes]
  cases isa <;> lem_rfl

-- Capture the outer pick in the initializer. The consumer sees the
-- local function and takes its grouping from the later list argument.
private def trials (isa : Bool) : Bool := Id.run do
  let accepts := fun src =>
    match parseSources [("use.lem",src)] with
    | .error _ => none
    | .ok xs => some (linkAfter (d isa).prepared.hooks (d isa).development xs).isOk
  let one := fun item arg => "open import Gen
val apply_first : list " ++ item ++ " -> " ++ arg ++ " -> bool
let apply_first gs pick =
  let pick g = match g with (_name, f) -> f pick end in
  first (pick) gs"
  let two := fun l r => "open import Gen
val use : list " ++ l ++ " -> list " ++ r ++ " -> triple -> bool
let use gs hs X =
  let pick g = match g with (_name, f) -> f X end in
  twice pick gs hs"
  return accepts (one "nested_gen" "nested") == some true &&
    accepts (one "generator" "nested") == some false &&
    accepts (one "nested_gen" "triple") == some false &&
    accepts ((one "generator" "triple").replace "f pick" "f g") == some false &&
    accepts (two "generator" "generator") == some true &&
    accepts (two "generator" "nested_gen") == some false &&
    accepts (two "nested_gen" "generator") == some false

#guard [false,true].all trials

run_cmd do
  for n in [``Supplies.grouping, ``Context.functionKey?, ``Linker.suppliedFunction?, ``recovered, ``capture] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Pattern.Linker.Keys.Local.Tests
