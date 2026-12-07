module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeResolve.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Wat.Module.Defs

@[expose] public section

/-! # What the native printer's pre-layout passes need of a body, and the shared header

Before layout, `Wat.renderModule .plain m` refuses any `(@if …)`, then runs
`SugarExpand.expandChecked`, `Resolve.declareRefs` and `Aliases.expand`. `BodyFixed body`
collects the facts about the body alone under which each of these passes leaves a function body
unchanged. It says nothing about the module around the body. The obligations on the module
header are separate (see `PreLayout.Thms`).

`oneFuncLowered t body` is the single-function module shape that the operator-tree and
constant-tree models (`treeLowered`, `ctreeLowered`) share, with the body left open:
* a type field `typesField t`: `(type $t_0 (func (param T) (param T) (result T)))`;
* a function `$f_0` with type use `funcTypeUse t`, no locals, the given body and the export
  `"run"`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The body facts the pre-layout passes need: the body is a fixed point of sugar expansion and
of alias expansion under any alias definitions, it passes the sugar check, references no
function by `ref.func`, and contains no `(@if …)` in its preorder. -/
structure BodyFixed (body : List Target.TInstr) : Prop where
  preorder : Target.preorderList body = body
  sugar : SugarExpand.instrs body = body
  check : SugarExpand.checkInstrs body = .ok ()
  aliases : ∀ ds : Aliases.Defs, Aliases.instrs ds body = .ok body
  refFree : Resolve.refFuncs body = []
  ifFree : ∀ id tu ls ex p, Wat.hasIfAnnotation (.func id tu ls body ex p) = false

/-- The shared type field. -/
def typesField (t : Silmaril.Wasm.IntType) : Target.Text.ModuleField :=
  .types #[(some "t_0",
    { typ := .func { params := #[(none, tval t), (none, tval t)], results := #[tval t] },
      supertype := none, final := true, descriptor := none, describes := none })]

/-- The shared function type use. -/
def funcTypeUse (t : Silmaril.Wasm.IntType) : Target.TTypeUse :=
  (some (.id "t_0"), some { params := #[(some (Convert.localName 0), tval t),
    (some (Convert.localName 1), tval t)], results := #[tval t] })

/-- The single-function module shape with the body left open. -/
def oneFuncLowered (t : Silmaril.Wasm.IntType) (body : List Target.TInstr) : Target.Text.Module :=
  { name := none
    fields := [typesField t, .func (some "f_0") (funcTypeUse t) [] body ["run"] none] }

end Silmaril.Wasm.Wax.Full.Decompile.Param
