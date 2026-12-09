module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncText.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32ModuleLower.Defs

@[expose] public section

/-! # Wax's native `.plain` text of the lowered `f32` constant module

The lowered module is `F32ModuleLower.constF32Lowered (f32Text b)` (#9388):
* a type field `$t_0 = (func (result f32))`;
* a function `$f_0` exported as `"run"`, with that type, no locals, and the body
  `[.const (.f32 (f32Text b))]`, where `f32Text b` is the decompiler's sign and magnitude text.

* `constF32Header` and `constF32HeaderText` are its header lines and their text. They are built
  from the production layout functions, as `ConstIntWat.constHeader` is.
* `constF32BodyLine b` is the body line `f32.const <f32Text b>` at depth 1, and
  `constF32WatText b` is the whole module text: the header, that line, then `)`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.F32Wat

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The type field's entries. -/
def constF32Types : Target.RecType TIdx String :=
  #[(some "t_0",
    { typ := .func { params := #[], results := #[.f32] },
      supertype := none, final := true, descriptor := none, describes := none })]

/-- The function's type use. -/
def constF32TypeUse : TTypeUse := (some (.id "t_0"), some { params := #[], results := #[.f32] })

/-- The header lines: the type field, then the function's head, signature and locals. -/
def constF32Header : List Wat.Line :=
  Wat.recLines 0 constF32Types ++
    Wat.funcHeadLines 0 ("func" :: Wat.optId (some "f_0") ++ Wat.exportToks ["run"] ++
      (constF32TypeUse.1.map fun i => [Wat.paren ["type", Wat.idx i]]).getD [])
      (Wat.sigItems constF32TypeUse) ++
    Wat.fillLines 1 []

/-- The header, rendered. -/
def constF32HeaderText : String :=
  String.join (constF32Header.map fun l => l.render ++ "\n")

/-- The body line: `f32.const <f32Text b>` at depth 1. (`FlatLineLex.straightWords` has no `f32`
case, so the line is spelled out here rather than through `flatBodyText`.) -/
def constF32BodyLine (b : BitVec 32) : Wat.Line := ⟨1, "f32.const " ++ F32ModuleLower.f32Text b⟩

/-- The module text. -/
def constF32WatText (b : BitVec 32) : String :=
  constF32HeaderText ++ ((constF32BodyLine b).render ++ "\n") ++ ")\n"

end Silmaril.Wasm.Wax.Full.Decompile.Param.F32Wat
