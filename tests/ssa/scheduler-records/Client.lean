module

import Silmaril.SSA.SchedulerRecords.Examples.Thms
import Silmaril.SSA.SchedulerRecords.History.Thms
import Silmaril.SSA.SchedulerRecords.Limits.Thms
import Silmaril.SSA.SchedulerRecords.Exchange.Cells.Thms

/-! # Clients of Neel Krishnaswami's record equations

Independent applications. See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/scheduler-records.md`. -/

namespace SSA.SchedulerRecords.Client
open Ref SSA.Std BasePreservation.Escape ReturningRecords.Scheduler
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy} {A : sig.Ty}
    {L : LTyR (model N) Γ l} {P Q : Assn (model N) (A :: Γ)} {φ ψ : Fx}
    {r s : Reg sig (Bit :: A :: Γ) l} {v w : Tm sig .pure (A :: Γ) .unit}
    {x y : RTm (model N) Γ l (.lab (.arr A))}

local notation "I" => model N

/-- Combine two arbitrary cuts. A leading query supplies the rewrite.
Neither intermediate program has to accept the union. -/
theorem two_cuts (h : RecordSaturation.Straight r) (g : RecordSaturation.Straight s)
    (a : Proven (.eqLab L (.lam (.op .ch v (realize I r))) x (.arr A P φ)))
    (b : Proven (.eqLab L x (.lam (.op .ch w (realize I s))) (.arr A P φ)))
    (c : Proven (.eqLab L (.lam (.op .ch v (realize I r))) y (.arr A Q ψ)))
    (d : Proven (.eqLab L y (.lam (.op .ch w (realize I s))) (.arr A Q ψ))) :
    Proven (.eqLab L (.lam (.op .ch v (realize I r))) (.lam (.op .ch w (realize I s)))
      (.arr A (P.or Q) (φ.both ψ))) :=
  meet (head v r) (head w s) (.straight (branch_straight h) (branch_straight g)) (a.transLab b) (c.transLab d)

/-- The key used to check the singleton is absent from the conclusion. -/
theorem hidden_cell (φ : Fx) :
    Proven (.eqLab (Example.exits (Γ := [])) (Example.term false) (Example.term true)
      (.arr RecordBasis.Example.Loc HandlerChains.Cells.both φ)) := by
  rw [← Example.hidden_key]
  exact Example.hide φ

/-- Both uniform equations pass at the wrong cell, but even the larger
heap table cannot derive the original equation. -/
theorem wrong_cell (b : Bool) :
    Proven (.eqLab History.exits (resolve b (History.term true)) (resolve b (History.term false)) History.wrong) ∧
    ¬ Der (RuleCorrespondence.baseSpecs ℕ) (HeapTypicality.effects ℕ)
      (.eqLab History.exits (History.term true) (History.term false) History.wrong) :=
  ⟨History.uniform b, History.reject⟩

/-- Resolution and weakening both pass the semantic test. The
shifted comparison still has no derivation. -/
theorem shifted (n : ℕ) (φ : Fx) :
    let j := BaseStructure.wk Addr (Limits.comparison n φ)
    j.Valid ∧ (∀ b, (resolveJudg b j).Valid) ∧ ¬ Proven j :=
  ⟨(Limits.tests n φ).1, (Limits.tests n φ).2, (Limits.opening n φ).2⟩

/-- The heap table can change which physical reply is returned. -/
theorem exchanged :
    Der (RuleCorrespondence.baseSpecs ℕ) (HeapTypicality.effects ℕ)
      (.eqLab (exit ℕ []) (Limits.asks (Limits.pick false)) (Limits.asks (Limits.pick true)) Limits.allInputs) ∧
    ¬ AgreeLab (Limits.bindReplies false true (Limits.pick false))
      (Limits.bindReplies false true (Limits.pick true)) Limits.allInputs :=
  ⟨Limits.swap, Limits.ordered_failure false true Bool.false_ne_true⟩

open Exchange.Cells in
/-- The changed order matters even with the same addresses. -/
theorem changed_order (α β : Fx) :
    Der (RuleCorrespondence.baseSpecs ℕ) (HeapTypicality.effects ℕ)
      (.eqLab exits (term true) (term false) ((record 0 1 α).meet (record 1 0 β))) ∧
    ¬ Exchange.Aligned (tail true) (tail false) (((), 9), 6) (heap 1 0) ∧
    ¬ Exchange.Aligned (tail true) ((tail false).ren Ren.swap) (((), 9), 6) (heap 0 1) :=
  ⟨joined α β, neither⟩

/-- The middle label may depend on the witness being hidden. -/
theorem hide_cut {Y : sig.Ty} {B : Assn I (A :: Y :: Γ)}
    {u v : Reg sig (Bit :: Bit :: A :: Γ) l} {mid : RTm I (Y :: Γ) l (.lab (.arr A))}
    (hu : TypedCompleteness.Existing.existing u) (hv : TypedCompleteness.Existing.existing v)
    (ok : Exchange.Counts (RecordSaturation.hidden B) u v)
    (a : Der (RuleCorrespondence.baseSpecs N) (HeapTypicality.effects N)
      (.eqLab L.wk (RTm.lam (Exchange.queries u)).wk mid (.arr A B φ)))
    (b : Der (RuleCorrespondence.baseSpecs N) (HeapTypicality.effects N)
      (.eqLab L.wk mid (RTm.lam (Exchange.queries v)).wk (.arr A B φ))) :
    Der (RuleCorrespondence.baseSpecs N) (HeapTypicality.effects N)
      (.eqLab L (.lam (Exchange.queries u)) (.lam (Exchange.queries v)) (LTyR.arr A B φ).ex) :=
  Exchange.ex hu hv ok (a.transLab b)

end SSA.SchedulerRecords.Client
