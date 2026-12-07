module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncText.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeResolve.Defs

@[expose] public section

/-! # Wax's native `.plain` text of the lowered integer-constant module

The lowered integer-constant module is the zero-parameter, single-function module
`constIntLowered t b`:
* a type field `$t_0 = (func (result T))`;
* a function `$f_0` exported as `"run"`, with that type, no locals and the body
  `[.const (tconst t b)]`.

It is `constLowered (intSpelling b)` for `i32` and `constI64Lowered (intSpelling b)` for `i64`.

* `constHeader t` and `constHeaderText t` are its header lines and their text. They are built from
  the production layout functions, as `waxHeader` is for the two-parameter shape.
* `constWatText t b` is the whole module text: the header, the body line `T.const <spelling>` at
  depth 1, then `)`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Target

/-- The type field's entries. -/
def constTypes (t : Silmaril.Wasm.IntType) : Target.RecType TIdx String :=
  #[(some "t_0",
    { typ := .func { params := #[], results := #[tval t] },
      supertype := none, final := true, descriptor := none, describes := none })]

/-- The function's type use. -/
def constTypeUse (t : Silmaril.Wasm.IntType) : TTypeUse :=
  (some (.id "t_0"), some { params := #[], results := #[tval t] })

/-- The lowered integer-constant module. -/
def constIntLowered (t : Silmaril.Wasm.IntType) (b : BitVec t.width) : Target.Text.Module :=
  { name := none
    fields := [.types (constTypes t),
      .func (some "f_0") (constTypeUse t) [] [.const (tconst t b)] ["run"] none] }

/-- The header lines: the type field, then the function's head, signature and locals. -/
def constHeader (t : Silmaril.Wasm.IntType) : List Wat.Line :=
  Wat.recLines 0 (constTypes t) ++
    Wat.funcHeadLines 0 ("func" :: Wat.optId (some "f_0") ++ Wat.exportToks ["run"] ++
      ((constTypeUse t).1.map fun i => [Wat.paren ["type", Wat.idx i]]).getD [])
      (Wat.sigItems (constTypeUse t)) ++
    Wat.fillLines 1 []

/-- The header, rendered. -/
def constHeaderText (t : Silmaril.Wasm.IntType) : String :=
  String.join ((constHeader t).map fun l => l.render ++ "\n")

/-- The module text. -/
def constWatText (t : Silmaril.Wasm.IntType) (b : BitVec t.width) : String :=
  constHeaderText t ++ flatBodyText [.const (tconst t b)] ++ ")\n"

end Silmaril.Wasm.Wax.Full.Decompile.Param
