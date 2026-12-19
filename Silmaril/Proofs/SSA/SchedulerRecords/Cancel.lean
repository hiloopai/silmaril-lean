module

public import Silmaril.Proofs.SSA.SchedulerRecords.Types
import Silmaril.SSA.ReturningRecords.Scheduler.Thms

/-! Independent proofs for Neel Krishnaswami's base equations in *ssa-v2*.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/scheduler-records.md`. -/

public section
namespace SSA.SchedulerRecords.Proofs
open Ref SSA.Std ReturningRecords.Scheduler
open Silmaril.SSA.AssertionCompleteness (realize)
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
local notation "I" => model N
open BasePreservation.Escape
variable {L : LTyR (model N) Γ l} {M U : LTyR (model N) Γ k}
  {p q : Bool → RTm (model N) Γ l (.lab k)} {Y : sig.Ty} {B : LTyR (model N) (Y :: Γ) k}

theorem choose_wk (p : Bool → RTm I Γ l (.lab k)) (Y : sig.Ty) :
    (choose p).wk (A := Y) = choose (fun b => (p b).wk) := by
  change RTm.slet (.pair (p false).wk (p true).wk) ((realize I (route none k)).wk) = _
  rw [route_wk]
  rfl

theorem stable_wk (a : Stable p) : Stable (fun b => (p b).wk (A := Y)) :=
  fun b => (resolve_ren b _ _).trans (congrArg RTm.wk (a b))

/-- After resolution remove the stoup let by β only at a projection.
Neither handler is substituted inside a region. -/
theorem peel {m : Mode} (d : Proven (.lab m L (choose p) M)) (b : Bool) :
    Proven (.eqLab L (resolve b (choose p)) (resolve b (p b)) M) := by
  let T := M.set .none
  have a : Proven (.lab .part L (resolve b (p false)) T) := preserve b (branches d false)
  have c : Proven (.lab .part L (resolve b (p true)) T) := preserve b (branches d true)
  have h := Der.pair a c
  have force : Proven (.lab .part (T.prod T) (realize I (route (some b) k)) (T.set .none)) := by
    rw [← resolved]
    exact preserve b (routing T)
  dsimp only [choose, install, resolve]
  simp only [resolved]
  apply Der.effEqLab (M := T) (L := L) _ rfl (LTyR.set_set ..)
  cases b with
  | false =>
    have law := lift (contracts k).1 force
    have step := h.reflLab.congSletLab law
    exact step.transLab ((Der.stoupBetaLab (h.sletLab (.fst .stoup)) h.fst).transLab (.andBeta1 h.fst a))
  | true =>
    have law := lift (contracts k).2 force
    have step := h.reflLab.congSletLab law
    exact step.transLab ((Der.stoupBetaLab (h.sletLab (.snd .stoup)) h.snd).transLab (.andBeta2 h.snd c))

theorem separate (d : Proven (.eqLab L (choose p) (choose q) M)) (b : Bool) :
    Proven (.eqLab L (resolve b (p b)) (resolve b (q b)) M) := by
  obtain ⟨a, c⟩ := BasePreservation.Endpoints.label (fun _ _ _ _ h => h) d
  have first := (peel a b).effEqLab (M' := M) rfl (LTyR.set_set ..)
  have last := (peel c b).effEqLab (M' := M) rfl (LTyR.set_set ..)
  exact first.symmLab.transLab ((preserve b d).transLab last)

theorem assemble (e : ∀ b, Proven (.eqLab L (p b) (q b) M)) :
    Proven (.eqLab L (choose p) (choose q) M) :=
  ((Der.congPair (e false) (e true)).congSletLab (routing M).reflLab).effEqLab rfl (LTyR.set_set ..)

theorem equation_iff (a : Stable p) (c : Stable q) :
    Proven (.eqLab L (choose p) (choose q) M) ↔ ∀ b, Proven (.eqLab L (p b) (q b) M) := by
  refine ⟨fun d b => ?_, assemble⟩
  simpa only [a b, c b] using separate d b

theorem install_iff {x y : Lbl sig Γ (.prod k k) k}
    (e : LEqv x (route none k)) (f : LEqv y (route none k)) :
    Proven (.eqLab L (install p x) (install q y) M) ↔ Proven (.eqLab L (choose p) (choose q) M) := by
  have move {x y z w : Lbl sig Γ (.prod k k) k} (h : LEqv x z) (g : LEqv y w)
      (d : Proven (.eqLab L (install p x) (install q y) M)) :
      Proven (.eqLab L (install p z) (install q w) M) := by
    obtain ⟨a, c⟩ := BasePreservation.Endpoints.label (fun _ _ _ _ h => h) d
    have first := (recode h a).effEqLab (M' := M) rfl (LTyR.set_set ..)
    have last := (recode g c).effEqLab (M' := M) rfl (LTyR.set_set ..)
    exact first.symmLab.transLab (d.transLab last)
  exact ⟨move e f, move e.symm f.symm⟩

end SSA.SchedulerRecords.Proofs
