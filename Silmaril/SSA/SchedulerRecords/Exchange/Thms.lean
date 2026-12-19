module

public import Silmaril.SSA.SchedulerRecords.Exchange.Defs
public import Silmaril.SSA.RecordSaturation.Names.Defs
public import Silmaril.SSA.RuleCorrespondence.HeapRules
import Silmaril.Proofs.SSA.SchedulerRecords.Exchange
import Silmaril.SSA.RuleCorrespondence.Heap
import Silmaril.SSA.RuleCorrespondence.Labels

/-! # Matching two scheduler replies in an order that can vary with the heap

Independent proofs of cases of Neel Krishnaswami's two proposed record rules.
Uses the fourteen typed heap schemas. No restriction on either premise proof.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/scheduler-records.md`.
-/

public section
namespace SSA.SchedulerRecords.Exchange
open Ref SSA.Std ReturningRecords.Scheduler TypedCompleteness.Existing RuleCorrespondence
open Silmaril.SSA.AssertionCompleteness (realize)
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
local notation "I" => model N
local notation "H" => Der (baseSpecs N) (HeapTypicality.effects N)
variable {P : Assn (model N) Γ} {L : LTyR (model N) Γ l} {r s : Reg sig (Bit :: Bit :: Γ) l}

/-- The return sets of the whole region are the union over all four reply pairs. -/
theorem results (r : Reg sig (Bit :: Bit :: Γ) l) (γ : (model N).env Γ) (w : Heap N)
    (o : Nom.Res N ((model N).lab l × Heap N)) :
    (model N).M.ExitsTo ((queries r).den γ) w o ↔
      ∃ a b : Reply, (model N).M.ExitsTo ((realize I r).den ((γ, a), b)) w o :=
  Proofs.results r γ w o

/-- One of the two orders matches all four reply pairs at this input.
A single order for all heaps or environments is unnecessary. -/
theorem matching (hr : existing r) (hs : existing s) (ok : Counts P r s)
    (e : EqReg L (queries r) (queries s) P) (γ : (model N).env Γ) (w : Heap N) (hw : w ∈ P.sat γ) :
    Aligned r s γ w ∨ Aligned r (s.ren Ren.swap) γ w :=
  Proofs.matching hr hs ok e γ w hw

/-- A known pointwise matching suffices even if the count cannot be
observed. The two assertions used for disjunction are equivariant. -/
theorem glue (hr : existing r) (hs : existing s)
    (dr : TypReg L.wk.wk (realize I r) P.wk.wk) (ds : TypReg L.wk.wk (realize I s) P.wk.wk)
    (h : ∀ γ w, w ∈ P.sat γ → Aligned r s γ w ∨ Aligned r (s.ren Ren.swap) γ w) :
    H (.eqReg L (queries r) (queries s) P) :=
  Proofs.glue hr hs dr ds h

/-- Comparing complete programs suffices. Neither cut terms nor a fixed
order of the two calls occur in the test. -/
theorem region_iff (hr : existing r) (hs : existing s) (ok : Counts P r s) :
    H (.eqReg L (queries r) (queries s) P) ↔ EqReg L (queries r) (queries s) P :=
  ⟨fun h => base_sound h, Proofs.region hr hs ok⟩

variable {A Y : sig.Ty} {P Q : Assn (model N) (A :: Γ)}
  {x y : Reg sig (Bit :: Bit :: A :: Γ) l} {φ ψ : Fx}

theorem label_iff (hr : existing x) (hs : existing y) (ok : Counts P x y) :
    H (.eqLab L (.lam (queries x)) (.lam (queries y)) (.arr A P φ)) ↔
      EqLab L (.lam (queries x)) (.lam (queries y)) (.arr A P φ) :=
  ⟨fun h => base_sound h, Proofs.label hr hs ok⟩

/-- Binary meet when common returns determine the reply count. The continuations may
read, write and free, with arbitrary finite control flow. -/
theorem meet (hr : existing x) (hs : existing y) (ok : Counts (P.or Q) x y)
    (a : H (.eqLab L (.lam (queries x)) (.lam (queries y)) (.arr A P φ)))
    (b : H (.eqLab L (.lam (queries x)) (.lam (queries y)) (.arr A Q ψ))) :
    H (.eqLab L (.lam (queries x)) (.lam (queries y)) ((LTyR.arr A P φ).meet (.arr A Q ψ))) :=
  Proofs.label hr hs ok (label_meet_iff.mpr ⟨base_sound a, base_sound b⟩)

/-- Hide an arbitrary witness. At the arrow the argument remains
bound while the older witness variable is hidden. -/
theorem ex {B : Assn (model N) (A :: Y :: Γ)} (hr : existing x) (hs : existing y)
    (ok : Counts (RecordSaturation.hidden B) x y)
    (a : H (.eqLab L.wk (RTm.lam (queries x)).wk (RTm.lam (queries y)).wk (.arr A B φ))) :
    H (.eqLab L (.lam (queries x)) (.lam (queries y)) (LTyR.arr A B φ).ex) :=
  Proofs.label hr hs ok (label_ex_iff.mpr (base_sound a))

end SSA.SchedulerRecords.Exchange
