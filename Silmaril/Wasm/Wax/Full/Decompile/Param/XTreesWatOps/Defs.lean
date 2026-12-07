module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreesWat.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CallGlobal.Defs

/-! # The canonical read-back profile of `XTrees` code, with the added instruction families

`XWatInstr` is an XTrees-specific read-back profile. It extends the instructions `XTrees` uses
from `Wat.Total.CallInstr` with five more instruction families:
* float comparisons (`floatRelOp`);
* `eqz` (`intTestOp _ .eqz`);
* float unary operators (`floatUnOp`);
* integer unary operators that the printer names (`intUnOp t op` with `intUnName t op` defined);
* numeric conversions (`convert`).

`block` and `if` with a numeric or empty block type close it, nested arbitrarily. Each added
leaf is a production `Nullary` instruction, and its canonical inverse is proved in
`ParamXTreesWatOps`. `XWatFunctionsExports` is `CallFunctionsExports`'s module shape with
`XWatInstr` bodies.

`XTree.InWat` admits every `XTrees` node kind except `select`. The production canonical
sequence parser `parseInstructionsFuel?` has no `select` case, so canonical read-back cannot
cover it without a production change. For `iun`, it asks that the printer names the operator.

These are read-back conditions on syntax, not Wasm validation. The shared printer, parser and
read-back interfaces are unchanged.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril.Wasm (IntRelOp FloatRelOp FloatUnOp IntUnOp ConvertOp FuncIdx BlockType FloatType)

/-- The canonical read-back profile of `XTrees` code. -/
inductive XWatInstr : Silmaril.Wasm.Instr → Prop where
  | leaf {i : Silmaril.Wasm.Instr} (h : LocalStraightInstr i) : XWatInstr i
  | intRelOp (t : Silmaril.Wasm.IntType) (op : IntRelOp) : XWatInstr (.intRelOp t op)
  | floatRelOp (t : FloatType) (op : FloatRelOp) : XWatInstr (.floatRelOp t op)
  | eqz (t : Silmaril.Wasm.IntType) : XWatInstr (.intTestOp t .eqz)
  | floatUnOp (t : FloatType) (op : FloatUnOp) : XWatInstr (.floatUnOp t op)
  | intUnOp (t : Silmaril.Wasm.IntType) (op : IntUnOp) (h : (Text.Core.intUnName t op).isSome) :
      XWatInstr (.intUnOp t op)
  | convert (op : ConvertOp) : XWatInstr (.convert op)
  | call (x : FuncIdx) : XWatInstr (.call x)
  | block {bt : BlockType} {body : List Silmaril.Wasm.Instr} (hbt : BlockTypeOK bt)
      (h : ∀ j ∈ body, XWatInstr j) : XWatInstr (.block bt body)
  | if_ {bt : BlockType} {l r : List Silmaril.Wasm.Instr} (hbt : BlockTypeOK bt)
      (hl : ∀ j ∈ l, XWatInstr j) (hr : ∀ j ∈ r, XWatInstr j) : XWatInstr (.if_ bt l r)

/-- Numeric locals, a declared type in `ds`, and an `XWatInstr` body. -/
def XWatFunctionIn (ds : List NumericDecl) (f : Silmaril.Wasm.Func) : Prop :=
  (∀ t ∈ f.locals, NumVal t) ∧ f.locals.length < 2 ^ 32 ∧
    (∀ i ∈ f.body, XWatInstr i) ∧ ∃ ps rs, ds[f.type.toNat]? = some (ps, rs)

/-- `CallFunctionsExports`'s module shape with `XWatFunctionIn` functions. -/
def XWatFunctionsExports (m : Wasm.Module) : Prop :=
  ∃ ds ims ms gs fs es, (∀ d ∈ ds, NumericDeclOK d) ∧
    (∀ im ∈ ims, NumericImportOK ds.length im) ∧ (∀ mt ∈ ms, mt.address = .i32) ∧
    (∀ g ∈ gs, NumConstGlobal g) ∧ (∀ f ∈ fs, XWatFunctionIn ds f) ∧
    (∀ e ∈ es, NameOK e.name ∧ ExportKindOK e.index) ∧
    m = typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es

mutual
/-- Every `XTrees` node kind except `select`; integer unary operators named by the printer. -/
def XTree.InWat : XTree → Bool
  | .local _ | .int _ _ | .flt _ _ => true
  | .tee _ a | .eqz _ a | .funop _ _ a | .cvt _ a => a.InWat
  | .bin _ _ a b | .fbin _ _ a b | .icmp _ _ a b | .fcmp _ _ a b => a.InWat && b.InWat
  | .block _ e => e.InWat
  | .ite _ c a b => c.InWat && a.InWat && b.InWat
  | .call _ args => XTree.InWats args
  | .iun t o a => (Text.Core.intUnName t o).isSome && a.InWat
  | .sel _ _ _ => false

/-- Every tree of a list is in `XTree.InWat`. -/
def XTree.InWats : List XTree → Bool
  | [] => true
  | a :: as => a.InWat && XTree.InWats as
end

/-- Every write's tree and the value tree are in `XTree.InWat`. -/
def XFnL.InWat (f : XFnL) : Bool := f.sets.all (fun w => w.2.InWat) && f.body.InWat

end Silmaril.Wasm.Wax.Full.Decompile.Param
