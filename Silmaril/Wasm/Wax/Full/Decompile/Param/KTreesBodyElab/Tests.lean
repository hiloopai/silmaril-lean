module

import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBodyElab.Thms
import Silmaril.Wasm.Wax.Full.Relocate.Defs

/-! # The body-elaboration premises are satisfiable on a mixed-width sample

A kernel-checked instance of `kfnElabs_all`. Its premises (`BodiesOk`, `callsOk`, the fuel bound)
hold on a four-function module with these trees:
* `f_0 : i32`: `f_1(x_0, x_1 + f_0(x_0, -7))`, a self-call with a negative literal argument,
  nested under a forward call;
* `f_1 : i32`: `x_0.rotl(x_1 * x_0)`, a rotation (numeric method call);
* `f_2 : i64`: `f_2(x_1, 5000000000 : i64) & x_0`, an `i64` self-call with a large literal
  argument, under a merging operator;
* `f_3 : i32`: `(3 - -4) | 2`, literals only: flexible until the result check settles them.

So the conclusion is not vacuous on these trees. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBodyElabTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

def sample : List (String × KFn) :=
  [("a", ⟨.i32, .call 1 (.param 0) (.bin .add (.param 1) (.call 0 (.param 0) (.lit (-7))))⟩),
   ("b", ⟨.i32, .bin .rotl (.param 0) (.bin .mul (.param 1) (.param 0))⟩),
   ("c", ⟨.i64, .bin .and (.call 2 (.param 1) (.lit 5000000000)) (.param 0)⟩),
   ("d", ⟨.i32, .bin .or (.bin .sub (.lit 3) (.lit (-4))) (.lit 2)⟩)]

def locsOf (f : KFn) : KFnLocs :=
  { field := ⟨1, 0⟩, id := ⟨1, 3⟩, ty := ⟨1, 9⟩, x0 := ⟨1, 12⟩, x1 := ⟨1, 20⟩, p0 := ⟨1, 12⟩,
    p1 := ⟨1, 20⟩, attrVal := ⟨2, 0⟩, attrSpan := ⟨2, 0⟩, body := [f.2.wax] }

example (fr : List (String × String × Bool)) (T0 T1 : KTyLocs) :
    ∀ y ∈ sample.zipIdx.zip (sample.map fun p => locsOf p.2), ∃ ib st,
      y.2.body = [ib] ∧ y.1.1.2.2.Shaped ib ∧
      KFnElabs (Elab.configWith fr false) (kEnvAt sample T0 T1 (sample.map fun p => locsOf p.2))
        y.1.2 y.1.1.2 y.1.1.1 y.2 [y.1.1.2.2.typedAt ib 3] st ∧
      st.nodes.size = 3 + y.1.1.2.2.cellCount ∧ StoreInv st 3 (kVal y.1.1.2.1) ∧
      ∀ j, j < 3 → st.nodes[j]? = some (.root (.valtype (kVal y.1.1.2.1))) := by
  refine kfnElabs_all fr sample T0 T1 _ (by simp [sample]) ?_ (by rfl) ?_
  · intro x hx
    simp only [sample, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
      List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp only [locsOf, relocInstrs] <;>
      rw [KTree.relocInstr_dummy_wax]
  · intro p hp
    simp only [sample, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [KTree.elabDepth, litDepth] <;> decide

end Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBodyElabTests
