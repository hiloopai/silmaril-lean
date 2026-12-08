module

public import Silmaril.Proofs.Machine.BNIL.VeIRActivationAccess
public import Silmaril.Proofs.Machine.BNIL.VeIRActivationCalls

public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

/-- The runtime can change byte allocations while the saved callers remain
    intact. Caller agreement depends only on the two local slot buffers. -/
theorem CallStackMatches.ofLocalCells {blocks : Blocks} {first base : Nat} {before after : VeIRCore.State}
    {src : List (Silmaril.Machine.BNIL.Frame × Nat)} {tgt : List (CallContinuation blocks first)}
    (matched : CallStackMatches blocks first before base src tgt)
    (words : ∀ i, first ≤ i → i < base → backingCell after .arena i = backingCell before .arena i)
    (flags : ∀ i, first ≤ i → i < base → backingCell after .localInit i = backingCell before .localInit i) :
    CallStackMatches blocks first after base src tgt := by
  induction matched with
  | nil => exact .nil _
  | @cons base source slot rest continuation continuations firstSlot below resultInCaller caller outer ih =>
    refine .cons firstSlot below resultInCaller ?_ (ih (fun i h hi => words i h (by omega)) (fun i h hi => flags i h (by omega)))
    intro i old lookup
    have index := (Array.getElem?_eq_some_iff.mp lookup).1
    obtain ⟨flag, word⟩ := caller i old lookup
    exact ⟨(flags _ (by omega) (by omega)).trans flag, fun v h => (words _ (by omega) (by omega)).trans (word v h)⟩

/-- A load or store keeps all suspended callers, even when it writes the
    byte allocation or changes the trace counter. -/
theorem AccessStepMatches.withCallers {calls : List Invocation} {blocks : Blocks} {setup : VeIR.Output} {layout : MemoryLayout}
    {slots first capacity base invocation : Nat} {dst : Option Nat} {t : VeIR.Output} {start out : VeIRCore.Frame}
    {cfg : SourceConfig} {step : Option SourceStep} {saved : List (CallContinuation blocks first)}
    (observation : AccessStepMatches calls blocks setup layout slots first capacity base invocation dst t start out cfg step)
    (stack : CallStackMatches blocks first start.state base cfg.stack saved) (reserved : VeIR.memoryResultSlot < first) :
    match step with
    | none => ActivationTrap blocks setup layout slots first capacity out
    | some (.returned _ _) => False
    | some (.next next) => if next.state.trace.size ≤ capacity then
        ExprFrameReady blocks setup layout slots first capacity base next.frame.vars t out ∧
        AccessMatches calls layout capacity invocation next.state out.state ∧
        CallStackMatches blocks first out.state base next.stack saved
      else ActivationTrap blocks setup layout slots first capacity out := by
  cases step with
  | none => exact observation
  | some result =>
    cases result with
    | returned _ _ => exact observation
    | next next =>
      by_cases fits : next.state.trace.size ≤ capacity
      · simp only [AccessStepMatches, ite_eq_left fits] at observation ⊢
        obtain ⟨sameStack, ready, effect, unchanged⟩ := observation
        have other (i : Nat) (below : i < base) : dst.map (base + ·) ≠ some i := by
          cases dst with
          | none => simp
          | some j => simp only [Option.map_some, ne_eq, Option.some.injEq]; omega
        have countBelow : VeIR.traceCountSlot < VeIR.memoryResultSlot := by decide
        exact ⟨ready, effect, sameStack ▸ stack.ofLocalCells
          (fun i lower upper => unchanged.arena i (by omega) (by omega) (other i upper))
          (fun i _ upper => unchanged.localInit i (other i upper))⟩
      · simpa only [AccessStepMatches, ite_eq_right fits] using observation

end Silmaril.Proofs.Machine.BNIL.VeIRSound
