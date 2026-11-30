module

import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Races.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Thms

namespace Silmaril.Semantics.Rust.RustBelt.CPS

open Operational (Location)

-- A fork inside a write operand can expose a race with its child under a case frame.
example (l : Location) (heap : Heap) :
    let child := Expr.case (.read .na1 (.lit (.loc l))) [.lit .poison]
    let start := Expr.write .na1 (.lit (.loc l)) (.fork child)
    ¬ Safe ([start], heap) := by
  dsimp only
  let read := Expr.read .na1 (.lit (.loc l))
  let child := Expr.case read [.lit .poison]
  let writer := Expr.write .na1 (.lit (.loc l)) (.lit .poison)
  intro safe
  have reach : Reaches _ ([writer, child], heap) :=
    .single ⟨[], .atomic (iris_primStep_iff.mpr
      ⟨rfl, .fill [.writeR .na1 (.lit (.loc l))] HeadStep.fork⟩) [] []⟩
  have poised : NextAccesses [writer, child] heap (.write, .na1) (.read, .na1) l :=
    ⟨[], writer, [], child, [], rfl, ⟨[], writer, .write rfl, rfl⟩,
      ⟨[.case [.lit .poison]], read, .read, rfl⟩⟩
  have compatible := safe_reachable_nonracing safe reach l (.write, .na1) (.read, .na1) poised
  simp [Operational.NonracingAccesses] at compatible

-- CAS retains both classifications under a context when distinct pointers may compare equal.
-- Its fault outcome alone refutes safety, even though it can also return false.
example {l dangling live : Location} {heap : Heap} (different : dangling ≠ live)
    (missing : heap.literalView dangling = none) (lookup : heap l = some ⟨.rst 1, .lit (.loc live)⟩) :
    let head := Expr.cas (.lit (.loc l)) (.lit (.loc dangling)) (.lit (.int 42))
    let thread := Expr.case head [.lit .poison]
    NextAccessThread thread heap (.read, .sc) l ∧ NextAccessThread thread heap (.write, .sc) l ∧
      ¬ Safe ([thread], heap) := by
  dsimp only
  let head := Expr.cas (.lit (.loc l)) (.lit (.loc dangling)) (.lit (.int 42))
  let context : Context := [.case [.lit .poison]]
  refine ⟨⟨context, head, .casFail rfl rfl lookup (.locNe different), rfl⟩,
    ⟨context, head, .casSuc rfl rfl lookup (.locUnallocL missing), rfl⟩, ?_⟩
  intro safe
  exact safe_not_reduce_to_stuck safe (context := context) (e := head) (List.mem_cons_self)
    Expr.stuck heap [] (.casStuck rfl rfl lookup (by decide) (.locUnallocL missing)) rfl

end Silmaril.Semantics.Rust.RustBelt.CPS
