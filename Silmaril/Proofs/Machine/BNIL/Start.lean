module

public import Silmaril.Proofs.Machine.BNIL.Live

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.Simulation
open Silmaril.Machine.BNIL VeIR.Plan

private theorem literals (xs : List UInt64) (h : Heap) :
    (xs.map (Scalar.lit VeIRCore.w64 ·)).mapM (Scalar.eval h) = .ok xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.mapM_cons, Scalar.eval, VeIRCore.w64, mask64_eq,
      bind, Except.bind, pure, Except.pure] at ih ⊢
    rw [ih]

/-- Each invocation starts with a new root frame, an empty return stack,
    and the memory, event log, and result prefix left by earlier calls. -/
theorem start {c : Config} {i : Nat} {inv : Invocation} {h : Heap} {s : State}
    {rets : List UInt64} (ok : Checked c) (get : c.calls[i]? = some inv)
    (world : World c h s rets) (len : rets.length = i) :
    ∃ f b vars out, entry c.p inv.target inv.args = .ok f ∧
      Live c (rootSite c i inv) f b vars [] out ∧ World c out s rets ∧
      Reaches c (invokeLabel i) h ((rootSite c i inv).point f.pc f.index) out 1 := by
  obtain ⟨cov, arity⟩ := root_covered ok.sites get
  have wf := functionWF ok.program cov.lookup
  obtain ⟨first, firstAt, found, empty⟩ := wf.first
  obtain ⟨vars, out, entered, size, writes, loc, same⟩ :=
    enter_sound (by have := ok.small; omega) cov.bounded wf.params arity
      (literals inv.args h) cov.lookup firstAt
  have lt := (List.getElem?_eq_some_iff.mp get).choose
  refine ⟨_, first, vars, out, entered,
    ⟨cov, Ready.entry firstAt found empty size, loc, .outer⟩,
    world.congr (by omega) (fun j hj => same j (.inl hj)), ?_⟩
  apply reaches_jump (invoke_mem get)
  simp only [invokeExit, Exit.eval, Site.first, firstAt, Option.getD_some, writes, bind,
    Except.bind, pure, Except.pure]

end Silmaril.Proofs.Machine.BNIL.Simulation
