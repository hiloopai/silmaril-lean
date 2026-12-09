module

public import Silmaril.Semantics.MaurerUB.Thms
public import Silmaril.Semantics.MaurerWP.Partial.Defs
public import Silmaril.Semantics.MaurerWP.Footprint.Thms

public section

namespace Silmaril.Semantics.MaurerWP.Proofs

open MaurerUB
universe u
variable (H : Machine.{u}) {m : Model H.computer.Op H.State}

/-- For a fixed interface, successful submodels follow identical paths and
read each reply at the same post-state. -/
theorem replies_of_success (h : Submodel m H.computer.step)
    (w : List H.A) (s t : H.State) (r : (H.withStep m).run w s = some t) :
    (H.withStep m).replies w s = H.replies w s := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨x, step, rest⟩ := (run_cons_some (H.withStep m).step a w s t).mp r
    have ref : H.step a s = some x := h (H.op a) s x step
    simp only [Machine.replies, step, ref, Option.bind_some]
    exact congrArg (Option.map (H.read a x :: ·)) (ih x rest)

theorem replies_of_run_eq (h : Submodel m H.computer.step)
    (w : List H.A) (s : H.State) (r : (H.withStep m).run w s = H.run w s) :
    (H.withStep m).replies w s = H.replies w s := by
  cases e : H.run w s with
  | none =>
    have failed := ((H.withStep m).replies_none_iff w s).mpr (r.trans e)
    exact failed.trans ((H.replies_none_iff w s).mpr e).symm
  | some t => exact replies_of_success H h w s t (r.trans e)

end Silmaril.Semantics.MaurerWP.Proofs
