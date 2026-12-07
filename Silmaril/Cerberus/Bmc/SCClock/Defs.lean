module

public import Silmaril.Cerberus.Bmc.ConcreteRC11.Defs

/-! The isolated `well_formed_sc_clk` assertion on evaluated C action metadata. -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.SCClock

variable {n : Nat}

/-- C Seq_cst, including fences, in either action partition; the guard, not
initial status or visibility, determines activity. -/
def eligible (event : Fin n → ConcreteRC11.Event) (active : Fin n → Bool) (a : Fin n) : Bool :=
  active a && decide ((event a).form.order = .seqCst)

def DistinctOn (selected : Fin n → Bool) (clock : Fin n → Int) : Prop :=
  ∀ a b, selected a = true → selected b = true → a ≠ b → clock a ≠ clock b

/-- `MemoryModelCommon.initialise`'s pair obligations, not CAT's acyclicity clock. -/
def Valid (event : Fin n → ConcreteRC11.Event) (active : Fin n → Bool)
    (clock : Fin n → Int) : Prop :=
  DistinctOn (eligible event active) clock

/-- Preserve all supplied clocks except unpinned active C Seq_cst clocks.
Use a fresh interval above the entire input so even negative pins are handled. -/
def complete (event : Fin n → ConcreteRC11.Event) (active keep : Fin n → Bool)
    (prior : Fin n → Int) (a : Fin n) : Int :=
  if eligible event active a && !keep a then
    ((Cat.vertices n).map prior).foldr max 0 + (a.val : Int) + 1
  else prior a

end Silmaril.Cerberus.Bmc.SCClock
