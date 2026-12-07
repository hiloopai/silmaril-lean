module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.ResultSpine.Defs

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.ResultSpine

variable {Ref : Type} [DecidableEq Ref] {n : Nat} {m : Maps Ref n}
  {s : Spine} {e : Fin n ≃ Fin n} {i : Fin n}

/-- A genuine pair in the supplied BindLet list, not just equal evaluations. -/
theorem Link.bindMember (l : Link m s e i) : (l.receiver, l.scalar) ∈ m.binds := by
  apply (List.mem_filter.mp (l.immediate.symm ▸ (List.mem_singleton_self _))).1

/-- Interpret the installed BindLet in one valuation. The conclusion can feed
an exact converter interpretation, but this lemma does not assume one. -/
theorem Link.receiver_value {α : Type} (l : Link m s e i) (eval : Ref → Option α)
    (satisfied : ∀ q ∈ m.binds, eval q.1 = eval q.2) :
    (m.operand s.argumentId).bind eval = eval l.scalar :=
  l.argumentExpr ▸ satisfied _ l.bindMember

end Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.ResultSpine
