module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreesWat.Defs
public import Silmaril.Wasm.Text.Core.Names

/-! # The `XTrees` node kinds covered by the `NumericBody` read-back profile

`XTree.InNumeric` admits every `XTrees` node kind except `select`, with operands again in the
subset. For an integer unary operator `iun t o a`, it asks that production names the operator
(`intUnName t o` defined); this is the printer-name bound of `Wat.Total.NumericInstr`.
`XFnL.InNumeric` asks it of every write tree and of the value tree.

`select` is excluded: the canonical sequence parser has no `select` case. The `XTrees`
definitions are used read-only.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

mutual
/-- Every `XTrees` node kind except `select`; integer unary operators named by the printer. -/
def XTree.InNumeric : XTree → Bool
  | .local _ | .int _ _ | .flt _ _ => true
  | .tee _ a | .eqz _ a | .funop _ _ a | .cvt _ a => a.InNumeric
  | .bin _ _ a b | .fbin _ _ a b | .icmp _ _ a b | .fcmp _ _ a b => a.InNumeric && b.InNumeric
  | .block _ e => e.InNumeric
  | .ite _ c a b => c.InNumeric && a.InNumeric && b.InNumeric
  | .call _ args => XTree.InNumerics args
  | .iun t o a => (Silmaril.Wasm.Text.Core.intUnName t o).isSome && a.InNumeric
  | .sel _ _ _ => false

/-- Every tree of a list is in `XTree.InNumeric`. -/
def XTree.InNumerics : List XTree → Bool
  | [] => true
  | a :: as => a.InNumeric && XTree.InNumerics as
end

/-- Every write's tree and the value tree are in `XTree.InNumeric`. -/
def XFnL.InNumeric (f : XFnL) : Bool := f.sets.all (fun w => w.2.InNumeric) && f.body.InNumeric

end Silmaril.Wasm.Wax.Full.Decompile.Param
