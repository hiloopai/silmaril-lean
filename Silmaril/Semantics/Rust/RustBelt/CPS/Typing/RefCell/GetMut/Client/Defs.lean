module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.GetMut.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Owned.Client.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.BeginLifetime.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

def refcellGetMutExtract (cell : Expr) : Expr :=
  .app (refcellIntoInner 1).toExpr [refcellBoolReturn.toExpr, cell]

def refcellGetMutEnd (cell ref : Expr) : Expr :=
  .letIn .anon (deleteExpr 1 ref) (.letIn .anon endLifetimeExpr (refcellGetMutExtract cell))

def refcellGetMutSet (cell ref p : Expr) : Expr :=
  .letIn .anon (.write .na1 p (.lit (.int 1))) (refcellGetMutEnd cell ref)

def refcellGetMutUse (cell ref : Expr) : Expr :=
  .letIn (.named "p") (.read .na1 ref) (refcellGetMutSet cell ref (.var "p"))

def refcellGetMutCall (cell ref : Expr) : Expr :=
  .app refcellGetMut.toExpr [.recursive .anon [.named "loan"] (refcellGetMutUse cell (.var "loan")), ref]

def refcellGetMutBox (cell : Expr) : Expr :=
  .letIn (.named "r") (newExpr 1)
    (.letIn .anon (.write .na1 (.var "r") cell) (refcellGetMutCall cell (.var "r")))

def refcellGetMutStart (cell : Expr) : Expr :=
  .letIn .anon newLifetimeExpr (refcellGetMutBox cell)

def refcellGetMutClientCont : Value :=
  .recursive .anon [.named "cell"] (refcellGetMutStart (.var "cell")) rfl

/-- Construct a false Boolean RefCell, set its payload to true through the
returned unique reference, end its loan, and extract and read the payload. -/
def refcellGetMutClient : Expr :=
  .letIn (.named "r") (newExpr 1) (.letIn .anon (.write .na1 (.var "r") (.lit (.int 0)))
    (.app (refcellNew 1).toExpr [refcellGetMutClientCont.toExpr, .var "r"]))

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
