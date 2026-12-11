module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Literals.Thms

/-! # Check the symbol, dictionary and payload of the exact supplied literal -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Literals
open Core Elaboration
variable {w : World} {base : TypeModel} {hd : w.types = Library.Scalar.types base}
    (lib : Library.Adapter.Imports base w hd) (ctx : Classes.Adapter.Context) (ns : Namespace)
    {ps ls : List String} {Γ : Ctx ps.length ls.length} {a b : Ty ps.length} {l : Surface.Literal}

def atom? (t : Term w.frag Γ a) (op : Form lib ctx ns ps ⟨ls, Γ, .lit l, b⟩ Fin.elim0) :
    Option (Proposal w (X := Form lib ctx ns ps) code ready ⟨ls, Γ, .lit l, a⟩ t) :=
  if h : b = a then by
    subst a
    exact (same? w (code op (fun i => i.elim0)) t).map fun eq =>
      ⟨0, Fin.elim0, op, fun i => i.elim0, eq.down, trivial⟩
  else none

/-- Reuse the linker's absolute Num.Numeral lookup at the actual result
type. An equal value cannot substitute for the selected implementation. -/
def proposer (depth := 512) : Proposer w (X := Form lib ctx ns ps) code ready
  | ⟨_, _, .lit .unit, _⟩, t => atom? lib ctx ns t .unit
  | ⟨_, _, .lit (.bit _), _⟩, t => atom? lib ctx ns t .bit
  | ⟨_, _, .lit (.char _ k), _⟩, t =>
    if h : k < 256 then atom? lib ctx ns t (.char h) else none
  | ⟨_, _, .lit (.str ..), _⟩, t => atom? lib ctx ns t .string
  | ⟨ls, Γ, .lit (.num _ k), a⟩, t => do
    let .ok ⟨u, h⟩ := Classes.Adapter.convert ctx ns lib (Classes.Adapter.dictionaries ls Γ) default depth k a | none
    return ← atom? lib ctx ns t (.number u h)
  | _, _ => none

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Literals
