module

public import Silmaril.SSA.SchedulerRecords.Examples.Defs
public import Silmaril.SSA.SchedulerRecords.Thms
import Silmaril.SSA.ReturningRecords.Example.Thms

/-! Independent proofs for Neel Krishnaswami's base equations in *ssa-v2*.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/scheduler-records.md`. -/

public section
namespace SSA.SchedulerRecords.Example.Proofs
open SSA.Std Ref BasePreservation.Escape ReturningRecords.Scheduler
open ReturningRecords.Example (Loc K loop direct)
open Silmaril.SSA.AssertionCompleteness (realize)
variable {Γ : Ctx sig}
local notation "I" => model ℕ

private theorem cancelTag (b : Bool) : LEqv (.slet (dropTag (Γ := Γ)) (send b)) .stoup := by
  have a := LEqv.slet_beta (dropTag (Γ := Γ)) (send b)
  let v : Tm sig .pure (Loc :: Γ) (.prod Bit Loc) := .pair (bit b) (.var .z)
  let r : Reg sig (Loc :: Bit :: Loc :: Γ) K := .app .stoup (.var .z)
  have h := LEqv.arr_beta (LTm.letpair (.var .z) (.app .stoup (.var .z)) :
    Reg sig (.prod Bit Loc :: Loc :: Γ) K) v
  refine a.trans ((LEqv.lam_congr ?_).trans (LEqv.arr_eta _))
  apply h.trans
  have eq := LEqv.letpair_beta (bit b) (.var .z) r
  dsimp [r, v, LTm.subst₁, LTm.subst₂, LTm.subst, Tm.subst, Subst.lift, Subst.cons,
    LTm.wk, LTm.ren] at eq ⊢
  simpa using eq

theorem normalize (b : Bool) : LEqv (caller (Γ := Γ) b) (route none K) := by
  let r := route (Γ := Γ) none K
  have h : LEqv (if b then .snd (.pair .top r) else .fst (.pair r .top)) r := by
    cases b
    · exact .fst_pair ..
    · exact .snd_pair ..
  exact (LEqv.slet_congr h (cancelTag b)).trans (.slet_beta r .stoup)

theorem normal (b : Bool) : LEqv (program (Γ := Γ) b) (scheduled (impl b)) :=
  .slet_congr (.refl _) (normalize b)

theorem check (M : LTyR I Γ K) : HeapBranches M (impl false) (impl true) := by
  constructor
  · rintro (_ | _)
    · trivial
    · exact ReturningRecords.Example.is_heap.1
  · rintro (_ | _)
    · trivial
    · exact ReturningRecords.Example.is_heap.2
  · rintro (_ | _)
    · exact .inl ⟨trivial, trivial⟩
    · cases M with
      | arr _ P _ => exact .inr (.inl (ReturningRecords.Example.returning P))

theorem term_wk (b : Bool) (Y : sig.Ty) :
    (term (Γ := Γ) b).wk (A := Y) = term b := by
  cases b <;> dsimp [term, program, impl, caller, send, dropTag, route, jump, bit, loop,
    ReturningRecords.Example.body, direct, realize, RTm.wk, RTm.ren, Tm.ren, Ren.lift] <;> simp

end SSA.SchedulerRecords.Example.Proofs
