module

import Silmaril.Wasm.Execution.ForthEngine.Module.Thms

/-! ABI regressions. Module indices and store addresses are independent. -/

namespace Silmaril.Wasm.Execution.ForthEngine.Module

open Core Validation
variable {H : Type} {s : Store H} {mi : ModuleInst} {b : Bodies}

example (h : Installed s mi 5 27 b) :
    mi.funcs[12]? = some 34 ∧ Game.Accept.exportFunc? mi "step" = some 34 :=
  ⟨h.index .step, h.lookup .step⟩

example (h : Installed s mi 5 27 b) (x : BitVec 32) :
    InvokeOk s 31 [.i32 x] ∧ mi.types[8]? = some Export.peek.defined :=
  ⟨h.invokeOk .peek (.cons (.num _) .nil), h.typeAt .peek⟩

example (h : Installed s mi 5 27 b) : ¬ InvokeOk s 31 [] := by
  intro ok
  have eq := ((h.invokeOk_iff .peek).mp ok).length_eq
  cases eq

example (h : Installed s mi 5 27 b) (a : Nat) (v : MemInst) :
    Installed (s.setMem a v) mi 5 27 b := h.of_prefix (List.prefix_refl _)

-- The raw constructor wraps at 2³². Checked assembly must guard widths.
example : (Export.drive.idx (2^32 - 9)).toNat = 0 := by decide

end Silmaril.Wasm.Execution.ForthEngine.Module
