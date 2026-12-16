module

public import Silmaril.SSA.GimpleRTL.Defs
public import Silmaril.SSA.Selection.Thms
import Silmaril.Proofs.SSA.GimpleRTL.Lower

public section
namespace Silmaril.SSA.GimpleRTL
open Selection

/-- Includes the shift pattern and register aliases. -/
theorem Assign.step_expand (a : Assign) (s : Regs) : a.expand.step s = a.step s :=
  Proofs.SSA.GimpleRTL.step_expand a s

/-- Register dependencies retain their order and multiplicity. -/
theorem Assign.reads_expand (a : Assign) : a.expand.rhs.reads = a.reads :=
  Proofs.SSA.GimpleRTL.reads_expand a

theorem Assign.dst_expand (a : Assign) : a.expand.dst = a.dst := by
  cases a <;> rfl

theorem SetSI.frame (insn : SetSI) (s : Regs) (r : Nat) (h : r ≠ insn.dst) :
    insn.step s r = s r := by
  simp [SetSI.step, write, h]

theorem execute_expand (code : List Assign) (s : Regs) : execute (expand code) s = eval code s := by
  simp [execute, expand, eval, List.foldl_map, Assign.step_expand]

theorem valid_expand (g : CFG (List Assign)) :
    CFG.valid selected.check (CFG.lower expand g) = CFG.valid source.check g :=
  CFG.valid_lower _ _ _ (fun _ => rfl) g

/-- Expansion leaves control transfers and all live pseudo-registers unchanged. -/
theorem driver_expand (g : CFG (List Assign)) :
    CFG.driver execute (CFG.lower expand g) = CFG.driver eval g :=
  CFG.driver_lower _ _ _ execute_expand g

theorem run_expand (g : CFG (List Assign)) (fuel pc : Nat) (s : Regs) :
    (CFG.driver execute (CFG.lower expand g)).run fuel (pc, s) =
      (CFG.driver eval g).run fuel (pc, s) := by
  rw [driver_expand]

end Silmaril.SSA.GimpleRTL
