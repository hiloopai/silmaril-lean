module

public import Silmaril.SSA.PureEq.Thms
import Silmaril.SSA.PureEq.Json.Elab

/-! # Independent client of the public pure SSA replay interface -/

@[expose] public section

namespace Silmaril.SSA.PureEq.Example

def sig : Signature := ⟨8, ["x", "y"], ["f"], ["mix"]⟩
def x : Term sig := .input ⟨0, by decide⟩
def y : Term sig := .input ⟨1, by decide⟩
def f : Term sig → Term sig := .unary ⟨0, by decide⟩
def mix : Term sig → Term sig → Term sig := .binary (.symbol ⟨0, by decide⟩)

/-- The endpoints are written independently of the exporter and the JSON. -/
def optimization : Equation sig :=
  let a := f (.binary .add x (.binary .xor y y))
  ⟨mix a a, mix (f x) (f x)⟩

def congruence : Equation sig := ⟨f y, f x⟩
def inputsEqual : Equation sig := ⟨x, y⟩

def optimized : Certificate := pure_eq_json% "../../../examples/ssa/pure-eq/optimize.json"
def conditional : Certificate := pure_eq_json% "../../../examples/ssa/pure-eq/congruence.json"
def unmatched : Certificate := pure_eq_json% "../../../examples/ssa/pure-eq/open.json"

theorem optimize_ok : check [] optimization optimized = true := by decide +kernel
theorem conditional_ok : check [inputsEqual] congruence conditional = true := by decide +kernel
theorem no_hit : check [] congruence unmatched = false := by decide +kernel

theorem preserves (m : Model sig) : optimization.Holds m :=
  check_closed optimize_ok m

theorem under_premise (m : Model sig) (h : inputsEqual.Holds m) : congruence.Holds m :=
  check_sound conditional_ok m (by simpa [Satisfies] using h)

/-- Mutate a single rule application without changing any endpoint. -/
def changeReason (c : Certificate) (i : Nat) (r : Reason) : Certificate :=
  { c with steps := c.steps.modify i fun p => { p with reason := r } }

/-- Every row must fail against the *same* closed goal. Includes corrupt
metadata, same-arity operator substitution and disconnected but valid proofs. -/
def hostile : List Certificate := [
  { optimized with signature := { sig with width := 16 } },
  { optimized with signature := { sig with inputs := ["y", "x"] } },
  { optimized with signature := { sig with unary := ["other"] } },
  { optimized with nodes := optimized.nodes.set 0 (.input 2) },
  { optimized with nodes := optimized.nodes.set 4 (.unary 1 3) },
  { optimized with nodes := optimized.nodes.set 2 (.binary 0 1 1) },
  { optimized with nodes := optimized.nodes.set 2 (.xor 1 0) },
  { optimized with nodes := optimized.nodes.set 3 (.add 0 3) },
  { optimized with nodes := optimized.nodes ++ [.zero] },
  { optimized with nodes := optimized.nodes ++ [.unary 0 99] },
  { optimized with rhs := optimized.lhs },
  { optimized with lhs := 0, rhs := 0, steps := [⟨0, 0, false, .refl⟩] },
  { optimized with steps := optimized.steps.modify 1 fun p => { p with reverse := true } },
  changeReason optimized 1 (.law "absent" "BitVec.xor_self" 1),
  changeReason optimized 1 (.law "xor-self" "BitVec.add_zero" 1),
  changeReason optimized 1 (.law "xor-self" "BitVec.xor_self" 0),
  changeReason optimized 1 (.premise 0),
  changeReason optimized 2 (.cong [1, 0]),
  changeReason optimized 2 (.cong [1]),
  changeReason optimized 2 (.cong [0, 2]),
  changeReason optimized 9 (.trans 5 7),
  changeReason optimized 9 (.trans 5 14)
]

theorem rejects_hostile : hostile.all (fun c => !check [] optimization c) = true := by
  decide +kernel

theorem rejects_premise_changes :
    check [] congruence conditional = false ∧
    check [⟨y, x⟩] congruence conditional = false ∧
    check [inputsEqual] congruence (changeReason conditional 0 (.premise 1)) = false ∧
    check [inputsEqual] congruence { conditional with premises := [⟨0, 2⟩] } = false := by
  decide +kernel

/-- Even a small shared DAG can expand to an oversized tree. -/
theorem rejects_doubling :
    (elaborate sig (.input 0 :: (List.range 7).map fun i => .add i i)).isNone = true := by
  decide +kernel

end Silmaril.SSA.PureEq.Example
