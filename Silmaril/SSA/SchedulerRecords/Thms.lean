module

public import Silmaril.SSA.SchedulerRecords.Defs
public import Silmaril.SSA.BasePreservation.Endpoints.Thms
public import Silmaril.SSA.ReturningRecords.Scheduler.Thms
import Silmaril.Proofs.SSA.SchedulerRecords.Heap
import Silmaril.Proofs.SSA.SchedulerRecords.Head

/-! # Label equations with a leading scheduler choice

Independent results about Neel Krishnaswami's *ssa-v2*, base §4.11 and theory §1.9.
The equation table is empty. No test inspects the premise proofs.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/scheduler-records.md`.
-/

public section
namespace SSA.SchedulerRecords
open Ref SSA.Std ReturningRecords.Scheduler
open Silmaril.SSA.AssertionCompleteness (realize)
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
local notation "I" => model N
open BasePreservation.Escape RecordSaturation ReturningRecords

/-! ## Recover equations for arbitrary refined handlers -/

section Refined
variable {L : LTyR (model N) Γ l} {M U : LTyR (model N) Γ k}
  {p q : Bool → RTm (model N) Γ l (.lab k)} {Y : sig.Ty} {B : LTyR (model N) (Y :: Γ) k}

/-- Substitution is unnecessary at the client boundary. Routing itself
introduces no free variables. -/
theorem choose_wk (p : Bool → RTm I Γ l (.lab k)) (Y : sig.Ty) :
    (choose p).wk (A := Y) = choose (fun b => (p b).wk) := Proofs.choose_wk p Y

theorem Stable.wk (h : Stable p) : Stable (fun b => (p b).wk (A := Y)) := Proofs.stable_wk h

/-- Forward typing in either mode. The scheduler carries no demanded
entry grade. -/
theorem typed {m : Mode} (d : ∀ b, Proven (.lab m L (p b) M)) :
    Proven (.lab m L (choose p) (M.set .none)) :=
  (Der.pair (d false) (d true)).sletLab (Proofs.routing M)

/-- Both handlers are typable without entry promises, including if the
original typing was total. No condition on further scheduler calls. -/
theorem branches {m : Mode} (d : Proven (.lab m L (choose p) M)) (b : Bool) :
    Proven (.lab .part L (p b) (M.set .none)) := Proofs.branches d b

/-- Reduce the resolved term to its resolved handler at the original entry. -/
theorem peel {m : Mode} (d : Proven (.lab m L (choose p) M)) (b : Bool) :
    Proven (.eqLab L (resolve b (choose p)) (resolve b (p b)) M) := Proofs.peel d b

/-- A necessary test even for handlers making further scheduler calls. -/
theorem separate (d : Proven (.eqLab L (choose p) (choose q) M)) (b : Bool) :
    Proven (.eqLab L (resolve b (p b)) (resolve b (q b)) M) := Proofs.separate d b

/-- Reinstall both original handlers by pair and stoup congruence. -/
theorem assemble (e : ∀ b, Proven (.eqLab L (p b) (q b) M)) :
    Proven (.eqLab L (choose p) (choose q) M) := Proofs.assemble e

/-- An exact decomposition in the original syntax. The two component
equations need no opening, common derivation or termination test. -/
theorem equation_iff (a : Stable p) (c : Stable q) :
    Proven (.eqLab L (choose p) (choose q) M) ↔ ∀ b, Proven (.eqLab L (p b) (q b) M) :=
  Proofs.equation_iff a c

/-- A different test per reply can be used to refute an arbitrary equation. -/
theorem necessary {v w : RTm I Γ l (.lab k)} (d : Proven (.eqLab L v w M)) :
    Replies M v w := Proofs.necessary d

/-- Change an ordinary caller without weakening either its handler
or an equation about the complete client. -/
theorem recode {j : sig.LTy} {v : RTm I Γ l (.lab j)}
    {x y : Lbl sig Γ j k} {m : Mode} (e : LEqv x y)
    (a : Proven (.lab m L (.slet v (realize I x)) M)) :
    Proven (.eqLab L (.slet v (realize I x)) (.slet v (realize I y)) M) :=
  Proofs.recode e a

/-- Different ordinary callers, even with different internal tags, can
share the same scheduler test. The installed handlers may contain ghosts. -/
theorem install_iff {x y : Lbl sig Γ (.prod k k) k}
    (e : LEqv x (route none k)) (f : LEqv y (route none k)) :
    Proven (.eqLab L (install p x) (install q y) M) ↔ Proven (.eqLab L (choose p) (choose q) M) :=
  Proofs.install_iff e f

end Refined

/-! ## Original record rules for scheduled heap programs -/

variable {L : LTyR (model N) Γ l} {M U : LTyR (model N) Γ k} {Y : sig.Ty} {B : LTyR (model N) (Y :: Γ) k}
  {p q : Bool → Lbl sig Γ l k} {s t : Lbl sig Γ l k}

theorem fixed {a : sig.CTy} {u : LTm sig Γ l a} (h : HeapProgram u) (b : Bool) :
    resolve b (realize I u) = realize I u := Proofs.fixed h b

theorem HeapBranches.straight (a : ∀ b, Straight (p b)) (d : ∀ b, Straight (q b)) :
    HeapBranches M p q := Proofs.straight a d

/-- With the two §4.1 endpoint typings, two owned-heap comparisons
of the original terms characterize derivability. -/
theorem replies_iff (e : LEqv s (scheduled p)) (f : LEqv t (scheduled q)) (ok : HeapBranches M p q)
    (a : Proven (.lab .part L (realize I s) (M.set .none)))
    (d : Proven (.lab .part L (realize I t) (M.set .none))) :
    Proven (.eqLab L (realize I s) (realize I t) M) ↔ Replies M (realize I s) (realize I t) :=
  ⟨necessary, Proofs.complete e f ok a d⟩

/-- The original binary rule for endpoints reducible to one scheduler
query at each entry. The endpoint rewrites may be entirely different.
The entry domains, stoup, grades and two premise proofs are unrestricted. -/
theorem meet (e : LEqv s (scheduled p)) (f : LEqv t (scheduled q)) (ok : HeapBranches (M.meet U) p q)
    (d : Proven (.eqLab L (realize I s) (realize I t) M))
    (h : Proven (.eqLab L (realize I s) (realize I t) U)) :
    Proven (.eqLab L (realize I s) (realize I t) (M.meet U)) := Proofs.meet e f ok d h

/-- Hide any logical witness. Test the programs at the hidden record
only. Cuts in the premise may depend on the witness. -/
theorem ex (e : LEqv s (scheduled p)) (f : LEqv t (scheduled q)) (ok : HeapBranches B.ex p q)
    (d : Proven (.eqLab L.wk (realize I s).wk (realize I t).wk B)) :
    Proven (.eqLab L (realize I s) (realize I t) B.ex) := Proofs.ex e f ok d

/-! ## Automatic specialization at a leading query -/

variable {A : sig.Ty}

/-- No hypothesis on the continuation. Endpoint typings or the
equations being combined are not used to construct this rewrite. -/
theorem head (v : Tm sig .pure (A :: Γ) .unit) (r : Reg sig (Bit :: A :: Γ) l) :
    LEqv (.lam (.op (S := sig) .ch v r)) (scheduled (branch r)) := Proofs.head v r

theorem branch_straight {r : Reg sig (Bit :: A :: Γ) l} (h : Straight r) (b : Bool) :
    Straight (branch r b) := Proofs.branch_straight h b

theorem branch_heap {r : Reg sig (Bit :: A :: Γ) l} (h : HeapProgram r) (b : Bool) :
    HeapProgram (branch r b) := Proofs.branch_heap h b

end SSA.SchedulerRecords
