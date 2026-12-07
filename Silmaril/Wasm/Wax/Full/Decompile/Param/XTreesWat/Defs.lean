module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTrees.Defs

/-! # The `CallInstr` node subset of `XTrees`

`XTree.InCall` admits the node kinds whose code lies in the canonical read-back profile
`Wat.Total.CallInstr`:
* local reads;
* integer and float constants;
* `local.tee`;
* integer and float binary operators;
* integer comparisons;
* numeric `block` and `if`;
* direct calls.

Every operand must again be in the subset. It excludes float comparisons, `eqz`, float unary
operators, `select`, integer unary operators and conversions. Their instructions are outside
`CallInstr`, so this slice makes no claim about them.

`XFnL.InCall` asks it of every write's tree and of the value tree. The `XTrees` definitions
are used read-only.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

mutual
/-- The tree uses only `CallInstr` node kinds. -/
def XTree.InCall : XTree → Bool
  | .local _ | .int _ _ | .flt _ _ => true
  | .tee _ a => a.InCall
  | .bin _ _ a b | .fbin _ _ a b | .icmp _ _ a b => a.InCall && b.InCall
  | .block _ e => e.InCall
  | .ite _ c a b => c.InCall && a.InCall && b.InCall
  | .call _ args => XTree.InCalls args
  | .fcmp _ _ _ _ | .eqz _ _ | .funop _ _ _ | .sel _ _ _ | .iun _ _ _ | .cvt _ _ => false

/-- Every tree of a list uses only `CallInstr` node kinds. -/
def XTree.InCalls : List XTree → Bool
  | [] => true
  | a :: as => a.InCall && XTree.InCalls as
end

/-- Every write's tree and the value tree use only `CallInstr` node kinds. -/
def XFnL.InCall (f : XFnL) : Bool := f.sets.all (fun w => w.2.InCall) && f.body.InCall

end Silmaril.Wasm.Wax.Full.Decompile.Param
