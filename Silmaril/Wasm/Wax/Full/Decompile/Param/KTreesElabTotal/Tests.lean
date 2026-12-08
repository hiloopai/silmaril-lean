module

import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesElabTotal.Thms
import Silmaril.Wasm.Wax.Full.Relocate.Defs

/-! # Elaboration at any depth: nested direct calls with flexible literals

Kernel-checked instances of `kfnElabs_all_total`, whose premises are `kfnElabs_all`'s without the
depth bound:
* `sample`: nested direct calls whose arguments are flexible `i32` literals (their cells hold
  `.number` until the argument check settles them), a negative literal argument, a call nested
  in a call's argument, and an `i64` nested self-call with literal arguments;
* `deep n`: `f_0(1, f_0(1, … x_0))`, `n` nested direct calls with a flexible literal at each
  level. At `n = 50000` its `elabDepth` is `100000`, so `kfnElabs_all`'s bound
  `elabDepth ≤ 99999` fails (`deep_over_cap`), and `kfnElabs_all_total` still applies. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesElabTotalTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

def sample : List (String × KFn) :=
  [("a", ⟨.i32, .call 0 (.lit 5) (.call 1 (.lit (-3)) (.call 0 (.param 0) (.lit 7)))⟩),
   ("b", ⟨.i32, .call 1 (.lit 2) (.lit (-1))⟩),
   ("c", ⟨.i64, .call 2 (.lit (-9)) (.call 2 (.lit 4) (.param 1))⟩)]

def locsOf (f : KFn) : KFnLocs :=
  { field := ⟨1, 0⟩, id := ⟨1, 3⟩, ty := ⟨1, 9⟩, x0 := ⟨1, 12⟩, x1 := ⟨1, 20⟩, p0 := ⟨1, 12⟩,
    p1 := ⟨1, 20⟩, attrVal := ⟨2, 0⟩, attrSpan := ⟨2, 0⟩, body := [f.2.wax] }

theorem bodiesOk_locs (fs : List (String × KFn)) : BodiesOk fs (fs.map fun p => locsOf p.2) := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ : ∃ p ∈ fs, x = (p, locsOf p.2) := by
    induction fs with
    | nil => simp at hx
    | cons q fs ih =>
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨q, by simp, rfl⟩
      · obtain ⟨p, hp, rfl⟩ := ih hx; exact ⟨p, by simp [hp], rfl⟩
  simp only [locsOf, relocInstrs]
  rw [KTree.relocInstr_dummy_wax]

example (fr : List (String × String × Bool)) (T0 T1 : KTyLocs) :
    ∀ y ∈ sample.zipIdx.zip (sample.map fun p => locsOf p.2), ∃ ib st,
      y.2.body = [ib] ∧ y.1.1.2.2.Shaped ib ∧
      KFnElabs (Elab.configWith fr false) (kEnvAt sample T0 T1 (sample.map fun p => locsOf p.2))
        y.1.2 y.1.1.2 y.1.1.1 y.2 [y.1.1.2.2.typedAt ib 3] st ∧
      st.nodes.size = 3 + y.1.1.2.2.cellCount ∧ StoreInv st 3 (kVal y.1.1.2.1) ∧
      ∀ j, j < 3 → st.nodes[j]? = some (.root (.valtype (kVal y.1.1.2.1))) :=
  kfnElabs_all_total fr sample T0 T1 _ (by simp [sample]) (bodiesOk_locs sample) (by rfl)

/-- `n` nested direct calls `f_0(1, …)` around `x_0`. -/
def deep : Nat → KTree .i32
  | 0 => .param 0
  | n + 1 => .call 0 (.lit 1) (deep n)

theorem deep_callsOk (n : Nat) : (deep n).callsOk [.i32] = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [deep, KTree.callsOk, ih]

theorem deep_elabDepth (n : Nat) : (deep n).elabDepth = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : litDepth .i32 1 = 0 := by decide
    simp only [deep, KTree.elabDepth, h1, ih]; omega

/-- The old bound fails on `deep 50000`. -/
theorem deep_over_cap : ¬ (deep 50000).elabDepth ≤ 99999 := by
  rw [deep_elabDepth]; omega

def deepSample : List (String × KFn) := [("a", ⟨.i32, deep 50000⟩)]

example (fr : List (String × String × Bool)) (T0 T1 : KTyLocs) :
    ∀ y ∈ deepSample.zipIdx.zip (deepSample.map fun p => locsOf p.2), ∃ ib st,
      y.2.body = [ib] ∧ y.1.1.2.2.Shaped ib ∧
      KFnElabs (Elab.configWith fr false)
        (kEnvAt deepSample T0 T1 (deepSample.map fun p => locsOf p.2))
        y.1.2 y.1.1.2 y.1.1.1 y.2 [y.1.1.2.2.typedAt ib 3] st ∧
      st.nodes.size = 3 + y.1.1.2.2.cellCount ∧ StoreInv st 3 (kVal y.1.1.2.1) ∧
      ∀ j, j < 3 → st.nodes[j]? = some (.root (.valtype (kVal y.1.1.2.1))) :=
  kfnElabs_all_total fr deepSample T0 T1 _ (by simp [deepSample])
    (bodiesOk_locs deepSample) (by simp only [deepSample, callsOk, List.all_cons, List.all_nil,
      List.map_cons, List.map_nil, deep_callsOk, Bool.and_true])

end Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesElabTotalTests
