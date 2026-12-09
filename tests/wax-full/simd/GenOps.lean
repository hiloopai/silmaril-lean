import Silmaril.Wasm.Wax.Full.Elab.Simd.Defs

/-! Print `ops.wax`: one function per vector-op method of `Elab.Simd.Kind.all` that exists.

```sh
lake env lean tests/wax-full/simd/GenOps.lean > tests/wax-full/simd/ops.wax
```
-/

open Silmaril.Wasm.Wax.Full.Elab.Simd

def tyStr : Ty → String
  | .v128 => "v128" | .i32 => "i32" | .i64 => "i64" | .f32 => "f32" | .f64 => "f64"

def shuffleLanes : List Nat := [0, 17, 2, 19, 4, 21, 6, 23, 8, 25, 10, 27, 12, 29, 14, 31]

def imms (k : Kind) : List String :=
  match k.imm with
  | .none => []
  | .lane s => [toString (laneCount s - 1)]
  | .shuffle => shuffleLanes.map toString

def fn (k : Kind) : String :=
  let ps := k.operands.zipIdx.map fun (t, j) => s!"p{j}: {tyStr t}"
  let args := imms k ++ (k.operands.drop 1).zipIdx.map (fun (_, j) => s!"p{j+1}")
  s!"fn f_{k.name}({", ".intercalate ps}) -> {tyStr k.result} \{ p0.{k.name}({", ".intercalate args}); }"

#eval IO.println ("\n".intercalate (
  ["// SIMD value lane: one function per vector-op method of Elab.Simd.Kind.all (generated",
   "// from the Lean table, without the two that do not exist; see docs/projects/wasm-wax-full-simd-lane.md)."] ++
  (Kind.all.filter (·.exists_)).map fn))
