module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWaxLex.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The number of nodes in the structured source tree. -/
def STree.nodeCount : STree → Nat
  | .local _ => 1
  | .bin _ a b => a.nodeCount + b.nodeCount + 1
  | .blk e => e.nodeCount + 1
  | .ite c a b => c.nodeCount + a.nodeCount + b.nodeCount + 1

/-- The rendered `STree` statement and its structural budget for the production parser. -/
def stStmt (e : STree) : FnBodyRoundTrip.BodyStmt :=
  ⟨e.wax, e.stmtText 1, e.stmtKinds, 64 * e.nodeCount + 16⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
