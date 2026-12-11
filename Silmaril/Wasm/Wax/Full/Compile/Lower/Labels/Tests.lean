module

import Silmaril.Wasm.Wax.Full.Compile.Lower.Labels.Thms
meta import Silmaril.Wasm.Wax.Full.Compile.Lower.Labels.Thms

/-! # A label defined in a branch-table index -/

namespace Silmaril.Wasm.Wax.Full.Lower.Labels.Tests

/-- Only the index contributes definitions. The table targets are references. -/
example (targets : List Label) (idx : TypedInstr) (a : Annot) (h : Hints) :
    collect (.mk (.brTable targets idx) a h) = collect idx := by
  rw [collect_eq]
  simp [binders, Instr.desc, Conditions.instrChildren]

meta section

def one : TypedInstr := .mk (.int "1") ⟨#[], .dummy⟩ {}
def indexBlock : TypedInstr :=
  .mk (.block (some (.noLoc "loop")) ⟨[], [.i32]⟩ (.noLoc [one])) one.info {}
def table : TypedInstr := .mk (.brTable [.noLoc "exit"] indexBlock) one.info {}

#guard avoid none one none [table] == ["loop"]
#guard match ((freshLoopLabel (avoid none one none [table])).run ⟨{}, {}⟩).run
    { labels := ["exit"] } with
  | .ok ("loop2", _) => true
  | _ => false

end

end Silmaril.Wasm.Wax.Full.Lower.Labels.Tests
