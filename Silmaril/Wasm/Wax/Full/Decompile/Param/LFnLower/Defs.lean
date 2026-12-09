module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LFn.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LTreeDriver.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreePipeline.Defs

@[expose] public section

/-! # `LFn`: the lowered target and the lowering premise

These are the declared-local lowering lane's definitions for the source lane's `LFn` profile.
They mirror `DFn`'s `dLowered` and `Task.lowerD`.

* `lTcode f`: the lowered text code. It is `dlTcode` on the writes with their `Fin` index
  forgotten to `Nat`, then the value `f.e`.
* `lLowered f`: `dLowered`'s module shape, with locals `dlLocals f.t f.nl` (`x_2, …, x_{nl+1}`)
  and body `lTcode f`.
* `Task.lowerL f`: production `Lower.lowerModule` maps every module equal to the decompiled AST
  up to locations to exactly `lLowered f`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The lowered text code of an `LFn`. -/
def lTcode (f : LFn) : List Target.TInstr :=
  dlTcode f.t (f.ws.map fun w => (w.1.val, w.2)) f.e

/-- The explicit lowered module of an `LFn`. -/
def lLowered (f : LFn) : Target.Text.Module :=
  { name := none
    fields :=
      [ .types #[(some "t_0",
          { typ := .func { params := #[(none, tval f.t), (none, tval f.t)],
                           results := #[tval f.t] },
            supertype := none, final := true, descriptor := none, describes := none })],
        .func (some "f_0")
          (some (.id "t_0"), some { params := #[(some (Convert.localName 0), tval f.t),
            (some (Convert.localName 1), tval f.t)], results := #[tval f.t] })
          (dlLocals f.t f.nl)
          (lTcode f)
          ["run"]
          none ] }

/-- **The lowering premise** of the `LFn` profile. -/
def Task.lowerL (f : LFn) : Prop :=
  ∀ p, SameUpToLoc p (xtreesAstL [("run", f.toX)]) → Lower.lowerModule p = .ok (lLowered f)

end Silmaril.Wasm.Wax.Full.Decompile.Param
