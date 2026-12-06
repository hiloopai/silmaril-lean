module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeSource.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreePipeline.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs

@[expose] public section

/-! # The lowered target of the parameter-write subprofile, and its lowering premise

`pwLowered t ws e` is an explicit lowered text module (`Target.Text.Module`) for `pwMod t ws e`
(`XTreeSource.Defs`). It is the operator-tree lane's `treeLowered t e`, with the function body
replaced by `pwTcode t ws e`: each write's tree code, then `local.set $x_k`, then the value's code.
With no writes it is `treeLowered t e` (`pwLowered_nil`).

`Task.lowerPw t ws e` is the **lowering premise**. Production `Lower.lowerModule` must lower every
module equal to the decompiled AST up to locations to exactly `pwLowered t ws e`. It is stated
here, not proved. It is the parameter-write counterpart of the operator-tree lane's
`Task.lowerTree`, and with no writes it is equivalent to it (`lowerPw_nil_iff`). -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The text code of the body: each write's tree code and `local.set $x_k`, then the value's
code. -/
def pwTcode (t : Silmaril.Wasm.IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    List Target.TInstr :=
  ws.flatMap (fun w => w.2.tcode t ++ [.localSet (.id (Convert.localName w.1.val))]) ++ e.tcode t

/-- The explicit lowered module: `treeLowered t e`'s type and function, with body `pwTcode t ws e`.
-/
def pwLowered (t : Silmaril.Wasm.IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    Target.Text.Module :=
  { name := none
    fields :=
      [ .types #[(some "t_0",
          { typ := .func { params := #[(none, tval t), (none, tval t)], results := #[tval t] },
            supertype := none, final := true, descriptor := none, describes := none })],
        .func (some "f_0")
          (some (.id "t_0"), some { params := #[(some (Convert.localName 0), tval t),
            (some (Convert.localName 1), tval t)], results := #[tval t] })
          []
          (pwTcode t ws e)
          ["run"]
          none ] }

/-- **The lowering premise** of the parameter-write subprofile (not proved here). -/
def Task.lowerPw (t : Silmaril.Wasm.IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) : Prop :=
  ∀ p, SameUpToLoc p (xtreesAstL [("run", pwFn t ws e)]) →
    Lower.lowerModule p = .ok (pwLowered t ws e)

end Silmaril.Wasm.Wax.Full.Decompile.Param
