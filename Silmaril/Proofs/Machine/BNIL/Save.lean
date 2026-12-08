module

public import Silmaril.Proofs.Machine.BNIL.Action
public import Silmaril.Proofs.Machine.BNIL.Expr
public import Silmaril.Proofs.Machine.BNIL.Locals

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.Simulation

open Silmaril.Machine.BNIL VeIR.Plan

variable {c : Config} {a : Site} {inv : Invocation} {f : Frame} {stack : Stack}
    {s : State} {h : Heap} {rets : List UInt64}

/-- An outer return extends exactly the completed prefix of the return wire.
    Earlier results, byte cells and the trace are unchanged. -/
theorem saveOuter {i : Nat} {v : Word} {x : UInt64} (world : World c h s rets)
    (length : rets.length = i) (hi : i < c.calls.length) (small : c.size < 2^60)
    (he : v.eval h = .ok x) :
    ∃ h', evalWrites c.size h h ((ReturnTo.outer i).save v) = .ok h' ∧
      World c h' s (rets ++ [x]) := by
  have beforeBytes : 1 + i < c.byteBase := by unfold Config.byteBase; omega
  have beforeTrace : 1 + i < c.count := by unfold Config.count; omega
  have fits : 1 + i < c.size := by unfold Config.size Config.output; omega
  have after (j : Nat) (hj : c.byteBase ≤ j) :
      h.put (1 + i) x j = h j := by
    rw [Heap.put, ite_eq_right (by omega)]
  refine ⟨h.put (1 + i) x, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ReturnTo.save, evalWrites, eval_num, he, bind, Except.bind, fits, ite_true,
      toNat_word (show 1 + i < 2^64 by omega)]
  · rw [Heap.put, ite_eq_right (by omega)]; exact world.flag
  · intro j y lookup
    by_cases prev : j < rets.length
    · rw [List.getElem?_append_left prev] at lookup
      rw [Heap.put, ite_eq_right (by omega)]
      exact world.results j y lookup
    · have endBound := (List.getElem?_eq_some_iff.mp lookup).choose
      simp only [List.length_append, List.length_singleton] at endBound
      have last : j = rets.length := by omega
      rw [last, List.getElem?_concat_length] at lookup
      simp [Heap.put, last, length, Option.some.inj lookup]
  · intro j b lookup
    rw [after _ (by omega)]
    exact world.bytes j b lookup
  · apply world.trace.congr
    intro j lo _
    apply after
    unfold Config.count at lo
    omega

/-- An assignment reads its expression before either write. A failed
    expression takes the trap edge with the incoming heap intact. -/
theorem basic_assign {dst : Nat} {value : Expr} (ctx : Context c a inv f s h rets)
    (hd : dst < f.vars.size) (valid : value.validate f.vars.size = .ok ()) :
    Basic c a inv f stack s h rets (.assign dst value) := by
  have small := ctx.small
  have fits := ctx.fits
  have bound : a.base + 2 * f.vars.size ≤ 2^64 := by omega
  have flag := defined_eval ctx.locals bound value valid
  cases source : eval f.vars value with
  | error msg =>
    rw [source] at flag
    change (defined a.base value).eval h = .ok 0 at flag
    refine Or.inl ⟨msg, ?_, eval_error_ne_fuel source, ?_⟩
    · simp [stepStmt, source, bind, Except.bind]
    · simp [act, stmtAction, guardsEval, flag, bind, Except.bind, pure, Except.pure]
  | ok x =>
    rw [source] at flag
    change (defined a.base value).eval h = .ok 1 at flag
    have valueEval := word_eval ctx.locals bound value valid source
    obtain ⟨h', result, locals, same⟩ :=
      setLocal_sound (by omega) fits ctx.locals hd valueEval
    refine Or.inr ⟨f.vars.set! dst (some x), s, h', ?_, ?_, Array.size_set! .., locals, ?_, ?_⟩
    · simp [stepStmt, source, bind, Except.bind, pure, Except.pure]
    · simp [act, stmtAction, guardsEval, flag, result, bind, Except.bind, pure, Except.pure]
    · have installed := (List.getElem?_eq_some_iff.mp ctx.installed).choose
      have lo := ctx.lo
      have len := ctx.length
      apply ctx.world.congr
      · omega
      · exact fun i hi => same i (.inl (by omega))
    · exact fun i _ hi => same i (.inl hi)

end Silmaril.Proofs.Machine.BNIL.Simulation
