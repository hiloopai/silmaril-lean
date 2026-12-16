module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Indexed.Defs

/-! # A total MLIR model with effectful computations as values -/

@[expose] public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive.Indexed

open Silmaril.MLIR

variable {O : Pure.OpSignature} (M : Model (Instr O))

abbrev carrier : Ty → Type
  | .input Γ => Point M Γ
  | .computation k => Flow M (k.Value × M.State)
  | .observations R => Set (Traces.Observation M (row R))

/-- Interpret an arbitrary family of region callbacks. There is no
inspection of syntax and no invocation of a compiler. -/
noncomputable def model : Institution.Model (signature O) where
  carrier := carrier M
  op
    | Symbol.finish k t, xs, _, _ => finish M k t (xs 0)
    | Symbol.call op args _, xs, fs, _ => call M op args (fun p => fs 0 (fun _ => p) 0) (xs 0)
    | Symbol.branch t _ _, xs, fs, _ =>
        choose M t (fun p => fs 0 (fun _ => p) 0) (fun p => fs 1 (fun _ => p) 0)
          (fun p => fs 2 (fun _ => p) 0) (xs 0)
    | Symbol.loop .., xs, fs, _ =>
        loop M (fun p => fs 0 (fun _ => p) 0) (fun p => fs 1 (fun _ => p) 0)
          (fun p => fs 2 (fun _ => p) 0) (fun p => fs 3 (fun _ => p) 0) (xs 0)
    | Symbol.observe _, xs, _, _ => {o | Traces.treeObserves (chain M (xs 0) (publish M)) o}

noncomputable def run {s : Shape} (b : Body O s) : Run M s.1 s.2 :=
  fun p => b.denote (model M) (fun _ => p)

end Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive.Indexed
