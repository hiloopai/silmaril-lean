module

public import Silmaril.Logic.Lem.Classes.Adapter.Publication

/-! # Class lookup in the shared Lem type namespace -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Adapter
open Elaboration (Namespace Key)

/-- Observe the class key, nominal head and type binding at one spelling. -/
def typeSlots (ns : Namespace) (xs : Key) :=
  (classKey ns xs, ns.typeAt xs, ns.typeBindingAt xs)

/-- The enclosing module must be reachable and reserve the final spelling. -/
def ClassName (ns : Namespace) (xs k : Key) : Prop :=
  ∃ x m, xs.getLast? = some x ∧ Namespace.ContainsModule ns xs.dropLast m ∧
    m.symbols.typeReservations.lookup x = some k

end Silmaril.Logic.Lem.Classes.Adapter
