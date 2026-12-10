module

public import Mathlib.Basic.Rel
public import Silmaril.Languages.Rust.CellLowering.Defs
public import Silmaril.Languages.Rust.Quotation.Productions

/-! Rust syntax and Cell lowering as relations with explicit carriers. -/

@[expose] public section

namespace Silmaril.Languages.Rust.Relations

/-- The graph of successful complete parsing for the chosen production. -/
def parses (production : Quotation.Production) : SetRel String production.Result :=
  { pair | Quotation.parse production pair.1 = .ok pair.2 }

/-- A syntactic restriction as a partial identity on a fixed AST carrier. -/
def fragment {AST : Type*} (accepted : Set AST) : SetRel AST AST :=
  { pair | pair ∈ SetRel.id ∧ pair.1 ∈ accepted }

/-- Project exactly the legacy operands of the selected range AST. -/
def selectedOperands : SetRel RangeEnabledExpr Expr :=
  { pair | pair.1 = .operand pair.2 }

/-- The existing Cell call-admission relation, under explicit linkage and locals. -/
def cellCalls (linkage : CellLowering.Linkage) (locals : CellLowering.Locals) :
    SetRel Expr CellLowering.LocatedCall :=
  { pair | CellLowering.Call linkage locals pair.1 pair.2 }

end Silmaril.Languages.Rust.Relations
