module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32ModuleParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32BodyElab.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamF32ParseLit

/-! # The parsed `f32` literal is exactly `f32LitAt`

`F32ModuleParse.exprF32Lit` (#8770) parses the decompiled window `(±mag : f32)` to a node `e`
with `relocInstr Loc.dummy e = Convert.floatLit .f32 b`. The located literal of the elaboration
lane, `F32BodyElab.f32LitAt b lo lop li lc` (#9380), has syntactically empty hints. This topic
proves that the parsed node has that shape. The empty hints are a consequence of the parse, not an
assumption:

* `hints_of_reloc`: relocation keeps each hint field's `none`/`some` shape, so `relocHints
  Loc.dummy h = {}` gives `h = {}`.
* `reloc_f32LitAt_inv`: a node relocating to `Convert.floatLit .f32 b` is `f32LitAt b lo lop li
  lc` for some locations. In the negated case this covers the literal, `neg` and cast hints; in
  the positive case, the literal and cast hints. `lop` and `li` are unused there, and the witness
  picks `Loc.dummy` for them.
* `expr_f32LitAt`: wherever the `f32` window is followed by `;`, production `expr ts (n + 8) 0
  false` returns exactly `f32LitAt b lo lop li lc` for some source locations, and consumes the
  window.

So `F32BodyElab`'s `elabFuncWith_constF32` applies to the parsed body expression with no
hint premise.

**Scope.** Expression level, with the `;` follower. No module, byte or function-level claim, and
no production parser change.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.F32ParseLit

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.F32BodyElab
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL Silmaril.Wasm.Wax.Full.LexInt

/-- Relocation keeps hints' shape: a node relocating to empty hints has empty hints. -/
theorem hints_of_reloc {h : Hints} (hh : relocHints Loc.dummy h = {}) : h = {} :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32ParseLit.hints_of_reloc hh

/-- A node relocating to the decompiled `f32` literal is `f32LitAt` at some locations. -/
theorem reloc_f32LitAt_inv {e : Instr Loc} {b : BitVec 32}
    (h : relocInstr Loc.dummy e = Decompile.Convert.floatLit .f32 b) :
    ∃ lo lop li lc, e = f32LitAt b lo lop li lc :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32ParseLit.reloc_f32LitAt_inv h

/-- **The parsed `f32` literal is `f32LitAt`**, at its source locations, with empty hints. -/
theorem expr_f32LitAt (b : BitVec 32) {ts : Array LToken} {n i : Nat} {r : List Token}
    (h : (KL ts).drop i =
      f32LitKinds (floatNeg 8 23 b.toNat) (floatMag 8 23 b.toNat) ++ .semi :: r) :
    ∃ lo lop li lc, frun (Parse.expr ts (n + 8) 0 false) i = .ok ((f32LitAt b lo lop li lc, .plain),
      i + (f32LitKinds (floatNeg 8 23 b.toNat) (floatMag 8 23 b.toNat)).length) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32ParseLit.expr_f32LitAt b h

end Silmaril.Wasm.Wax.Full.Decompile.Param.F32ParseLit
