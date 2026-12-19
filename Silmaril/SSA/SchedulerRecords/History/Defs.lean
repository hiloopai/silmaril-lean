module

public import Silmaril.SSA.SchedulerRecords.Observable.Defs
public import Silmaril.SSA.SchedulerRecords.Examples.Defs

/-! # A read reached only after two different replies

Original clients of Neel Krishnaswami's five-action heap model.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/scheduler-records.md`. -/

@[expose] public noncomputable section
namespace SSA.SchedulerRecords.History
open Ref SSA.Std ReturningRecords.Scheduler Nom
open ReturningRecords.Example (Loc K)
open Silmaril.SSA.AssertionCompleteness (realize)
variable {Γ : Ctx sig}
local notation "I" => model ℕ

abbrev V : sig.Ty := .base .val
abbrev Packet : sig.Ty := .prod Bit (.prod Bit V)
abbrev Out : sig.LTy := .arr Packet
abbrev exits : LTyR I Γ Out := .arr Packet .top .one

def number (n : ℕ) : Tm sig .pure Γ V := .pop (S := sig) (.num n) .unit

/-- Return both physical replies with the contents. -/
def emit (b c : Bool) (v : Tm sig .pure Γ V) : Reg sig Γ Out :=
  .app .stoup (.pair (bit b) (.pair (bit c) v))

/-- Only the reply sequence false, true leads to a read.
The other implementation always puts zero in the packet. -/
def leaf (read b c : Bool) : Lbl sig Γ Out K :=
  if read && !b && c then .lam (.op (S := sig) .read (.var .z) (emit b c (.var .z)))
  else .lam (emit b c (number 0))

def second (read b : Bool) : Lbl sig Γ Out K := scheduled (leaf read b)
def tree (read : Bool) : Lbl sig Γ Out K := scheduled (second read)
abbrev term (read : Bool) : RTm I Γ Out (.lab K) := realize I (tree read)

/-- Own a cell containing n at the argument address, and the given disjoint heap. -/
def input (n : ℕ) (F : Assn I (Loc :: Γ)) : Assn I (Loc :: Γ) :=
  (pt (.var .z) (number n)).star F

abbrev record (n : ℕ) (φ : Fx) := LTyR.arr Loc (input 0 (RecordBasis.Example.cell n)) φ
abbrev wrong : LTyR I [] K := .arr Loc (input 1 .emp) .none

end SSA.SchedulerRecords.History
