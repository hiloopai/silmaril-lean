module

public import Silmaril.Logic.Lem.Directives.Refactoring.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Directives.Refactoring.Thms

/-! # Two outputs of Lem's refactoring backend

The first removes one stale rename from the output. The second retains
the original emitted lambda. See `tests/lem/refactoring.py` for the
command, upstream re-check and replay on both prover selections.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Refactoring.Examples
open Shallow

set_option maxRecDepth 131072
set_option maxHeartbeats 8000000

namespace Rename

def src := lem_files% ["example.lem" => "let my_fun x y z = z
declare {lem} rename function my_fun = my_fun'
declare lem target_rep function my_fun x y z = `my_fun'` (x, y) true z
let test a b c = my_fun a b c
assert yes : test false false true
"]

def dst := lem_files% ["example.lem" => "let my_fun' x y z=  z
declare lem target_rep function my_fun' x y z = `my_fun'` (x, y) true z
let test a b c=  my_fun' (a, b) true c
assert yes : test false false true
"]

def linked := Relinked.parsed src dst
  (success (Standard.prepare .hol src.val) (by lem_rfl)) (by lem_rfl) (by lem_rfl)
abbrev b := linked.val

/-- Both polymorphic functions and the assertion agree after re-linking. -/
theorem validated : b.Validated (renames src.val) :=
  ((b.validate (renames src.val)).toOption.get (by lem_rfl)).down

end Rename

namespace Capture

def src := lem_files% ["example.lem" => "val choose : bool -> bool -> bool
let choose a b = a
val first : bool -> bool -> bool
let lem_transform first x y = choose x y
val partial : bool -> bool -> bool
let partial y = first y
assert positive : partial true false
assert negative : partial false true
"]

def dst := lem_files% ["example.lem" => "val choose : bool -> bool -> bool
let choose a b=  a
val first : bool -> bool -> bool
let inline first x y = choose x y
val partial : bool -> bool -> bool
let partial y=  (fun y->choose y y)
assert positive : partial true false
assert negative : partial false true
"]

def linked := Relinked.parsed src dst
  (success (Standard.prepare .hol src.val) (by lem_rfl)) (by lem_rfl) (by lem_rfl)
abbrev b := linked.val

def left := lem_claim% b.before ["Example", "positive"]
def right := lem_claim% b.after ["Example", "positive"]

theorem flipped : left.claim.run = true ∧ right.claim.run = false :=
  ⟨by lem_rfl, by lem_rfl⟩

def x := lem_goal% b.before ["Example", "positive"]
def y := lem_goal% b.after ["Example", "positive"]

/-- Both texts typecheck. No proof of semantic correspondence exists
for the indicated observations, irrespective of the comparison algorithm. -/
theorem captured : ¬ b.Validated (renames src.val) := by
  rw [show renames src.val = [] by lem_rfl]
  exact fun h => Bool.noConfusion (flipped.1.symm.trans
    ((h.concrete x y (c := left.claim) (d := right.claim) (by lem_rfl) (by lem_rfl)).trans flipped.2))

example : (b.validate (renames src.val)).isOk = false := by lem_rfl

end Capture
end Silmaril.Logic.Lem.Directives.Refactoring.Examples
