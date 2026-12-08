module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBodyGrammar.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBody.Tests

/-! # Checks: a `KTree`'s resolved body meets the writer's per-body premises

The tree is `KTreesBody`'s `x_0 + f_0(x_1, 7)`. The general theorems give the four facts. On its
explicit resolved body, the decidable ones are also checked by evaluation. -/

public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBodyGrammarTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBodyTests

/-- The four facts on `c`, from the general theorems. -/
example : Binary.CoreGrammar.Frag.list c.bcode = true ∧ Binary.hasHints c.bcode = false ∧
    Target.attachHints [] c.bcode = .ok c.bcode ∧
    Silmaril.Wasm.Binary.Core.Expr.dataIdxs c.code = [] :=
  ⟨c.frag_bcode, c.hasHints_bcode, c.attachHints_bcode, c.dataIdxs_code⟩

/-- The grammar fact on `c`'s explicit body, by evaluation. -/
example : Binary.CoreGrammar.Frag.list
    [.localGet 0, .localGet 1, .const (kIntConst .i32 7), .call 0, .binOp (tnum .i32 .add)] =
      true := by decide

/-- The per-body premises in the form `multiOutput_decode` takes them, on `KTreesBody`'s
one-function family with `R` pinned to `c.bcode`. -/
example : ∀ p ∈ fs.map (fun p => (p.1, kmfn p.2)),
    Binary.CoreGrammar.Frag.list ((fun _ => c.bcode) p.2) = true ∧
      (Binary.hasHints ((fun _ => c.bcode) p.2) = false ∧
        Target.attachHints [] ((fun _ => c.bcode) p.2) = .ok ((fun _ => c.bcode) p.2)) :=
  fun _ _ => ⟨c.frag_bcode, c.hasHints_bcode, c.attachHints_bcode⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBodyGrammarTests
