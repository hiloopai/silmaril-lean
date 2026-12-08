module

import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnOutput.Thms

/-! # The resolver's full output: a two-function representative

The module has two functions:
* `$f_0 : (i32, i32) → i32` has one declared local, `x_2`. Its body is
  `x_2 = x_0; f_0(x_2, x_1)`.
* `$f_1 : (i64, i64) → i64` has none. Its body is `f_1(x_0, x_1)`.

Both are exported as `"run"`. The resolver's output is `multiOutput fs R`, and its `name` maps,
written out explicitly, are:
* functions `f_0`, `f_1`;
* the locals `x_0, x_1, x_2` of function 0 and `x_0, x_1` of function 1;
* types `t_0`, `t_1`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnOutputTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

abbrev lg (k : Nat) : Target.TInstr := .localGet (.id (Convert.localName k))
abbrev ls (k : Nat) : Target.TInstr := .localSet (.id (Convert.localName k))

/-- The identifier spellings `f_i`, `x_k` and `t_i`. -/
abbrev f := Convert.funcName
abbrev x := Convert.localName
abbrev t := Convert.typeName

abbrev body₀ : List Target.TInstr := [lg 0] ++ [ls 2] ++ [lg 2] ++ [lg 1] ++ [tcall 0]
abbrev body₁ : List Target.TInstr := [lg 0] ++ [lg 1] ++ [tcall 1]

abbrev bb₀ : List Target.BInstr :=
  [.localGet 0] ++ [.localSet 2] ++ [.localGet 2] ++ [.localGet 1] ++ [.call 0]
abbrev bb₁ : List Target.BInstr := [.localGet 0] ++ [.localGet 1] ++ [.call 1]

abbrev fs : List (String × MFn) := [("run", ⟨.i32, 1, body₀⟩), ("run", ⟨.i64, 0, body₁⟩)]

abbrev R (f : MFn) : List Target.BInstr := if f.nl = 1 then bb₀ else bb₁

theorem output_fs : Resolve.module_ {} (multiLowered fs) = .ok (multiOutput fs R) := by
  refine resolve_multiLowered_output fs R ?_
  intro p hp
  simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact .append (.append (.append (.append (.ofL (.localGet (by decide)))
      (.ofL (.localSet (by decide)))) (.ofL (.localGet (by decide))))
      (.ofL (.localGet (by decide)))) (.call (by decide))
  · exact .append (.append (.ofL (.localGet (by decide))) (.ofL (.localGet (by decide))))
      (.call (by decide))

/-- The `name` maps, explicitly. -/
theorem names_fs :
    multiNames fs =
      { functions := [(0, f 0), (1, f 1)]
        locals := [(0, [(0, x 0), (1, x 1), (2, x 2)]), (1, [(0, x 0), (1, x 1)])]
        types := [(0, t 0), (1, t 1)] } := rfl

/-- The resolver's `name` maps, on their own. -/
example : (Resolve.module_ {} (multiLowered fs)).map (·.metadata.names) =
    .ok { functions := [(0, f 0), (1, f 1)]
          locals := [(0, [(0, x 0), (1, x 1), (2, x 2)]), (1, [(0, x 0), (1, x 1)])]
          types := [(0, t 0), (1, t 1)] } := by
  rw [output_fs, ← names_fs]; rfl

end Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnOutputTests
