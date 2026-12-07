module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreesWat.Defs
public import Silmaril.Wasm.Text.Core.Names

/-! # The `XTrees` node kinds covered by the `SelectBody` read-back profile

`XTree.InSelect` admits every `XTrees` node kind, with operands again in the subset. For an
integer unary operator `iun t o a`, it asks that production names the operator (`intUnName t o`
defined); this is the printer-name bound of `Wat.Total.NumericInstr`. `select` (`sel a b c`) is
admitted: its code ends in the untyped `.select none`. `XTrees` has no typed `select` node.
`XFnL.InSelect` asks it of every write tree and of the value tree.

The `XTrees` definitions are used read-only.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

mutual
/-- Every `XTrees` node kind, including `select`; integer unary operators named by the printer. -/
def XTree.InSelect : XTree → Bool
  | .local _ | .int _ _ | .flt _ _ => true
  | .tee _ a | .eqz _ a | .funop _ _ a | .cvt _ a => a.InSelect
  | .bin _ _ a b | .fbin _ _ a b | .icmp _ _ a b | .fcmp _ _ a b => a.InSelect && b.InSelect
  | .block _ e => e.InSelect
  | .ite _ c a b => c.InSelect && a.InSelect && b.InSelect
  | .call _ args => XTree.InSelects args
  | .iun t o a => (Silmaril.Wasm.Text.Core.intUnName t o).isSome && a.InSelect
  | .sel a b c => a.InSelect && b.InSelect && c.InSelect

/-- Every tree of a list is in `XTree.InSelect`. -/
def XTree.InSelects : List XTree → Bool
  | [] => true
  | a :: as => a.InSelect && XTree.InSelects as
end

/-- Every write's tree and the value tree are in `XTree.InSelect`. -/
def XFnL.InSelect (f : XFnL) : Bool := f.sets.all (fun w => w.2.InSelect) && f.body.InSelect

end Silmaril.Wasm.Wax.Full.Decompile.Param
