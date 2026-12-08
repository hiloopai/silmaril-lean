module

public import Silmaril.Proofs.Machine.BNIL.Action
public import Silmaril.Proofs.Machine.BNIL.Expr
public import Silmaril.Proofs.Machine.BNIL.Locals
public import Silmaril.Proofs.Machine.BNIL.Memory

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.Simulation

open Silmaril.Machine.BNIL VeIR.Plan

variable {c : Config} {a : Site} {inv : Invocation} {f : Frame} {s : State}
  {h : Heap} {rets : List UInt64} {dst w : Nat} {en : Endian} {addr : Expr} {stack : Stack}

private theorem loadWrites {address value : Word} {x v : UInt64}
    (ctx : Context c a inv f s h rets) (hd : dst < f.vars.size) (hw : 0 < w ∧ w ≤ 8)
    (space : s.trace.size < c.capacity) (ha : address.eval h = .ok x) (hv : value.eval h = .ok v) :
    ∃ h', evalWrites c.size h h
          (setLocal a.base dst value ++ record c.count a.inv .load w address value) = .ok h' ∧
      Locals h' a.base (f.vars.set! dst (some v)) ∧
      World c h' {s with trace := s.trace.push ⟨inv.tag, .load, x, w, v⟩} rets ∧
      KeepsStack c a h h' := by
  have small := ctx.small
  have lo := ctx.lo
  have fits : c.count + 1 + 3 * c.capacity ≤ c.size := Nat.le_add_right _ _
  have length := ctx.length
  have installed := (List.getElem?_eq_some_iff.mp ctx.installed).choose
  obtain ⟨mid, assigned, locals, frame⟩ :=
    setLocal_sound (by omega) ctx.fits ctx.locals hd hv
  have world : World c mid s rets :=
    ctx.world.congr (by omega) (fun i hi => frame i (.inl (by omega)))
  obtain ⟨after, recorded, trace, write⟩ := record_sound .load world.trace
    ctx.world.trace.count_eq space fits small ctx.installed (Nat.lt_trans installed ctx.calls) hw ha hv
  have output : c.output = c.count + 1 + 3 * c.capacity := rfl
  have base : c.byteBase = 1 + c.calls.length := rfl
  have count : c.count = c.byteBase + c.layout.totalSize := rfl
  refine ⟨after, ?_, locals.congr ?_, ⟨?_, ?_, ?_, trace⟩, ?_⟩
  · rw [evalWrites_append, assigned]
    exact recorded
  · intro i hi _
    exact write i (.inr (by omega))
  · exact (write 0 (.inl (by omega))).trans world.flag
  · intro i word read
    have := (List.getElem?_eq_some_iff.mp read).choose
    exact (write (1 + i) (.inl (by omega))).trans (world.results i word read)
  · intro i b read
    exact (write _ (.inl (by
      have hb := (List.getElem?_eq_some_iff.mp read).choose
      rw [expectedSnapshot_length] at hb
      omega))).trans (world.bytes i b read)
  · intro i hi lt
    exact (write _ (.inr (by omega))).trans (frame _ (.inl lt))

private theorem load_oob_ne_fuel (x : UInt64) (w : Nat) :
    s!"out-of-bounds access at {x} width {w}" ≠ "instruction budget exhausted" := by
  intro eq
  have hh := congrArg (fun s : String => s.toList.head?) eq
  simp only [toString, String.toList_append] at hh
  change some 'o' = some 'i' at hh
  contradiction

/-- The guards are short-circuiting. A failed address, bounds or initialization
    check reaches the trap before evaluating any inadmissible memory operation. -/
theorem basic_load (ctx : Context c a inv f s h rets) (hd : dst < f.vars.size)
    (pos : 0 < w) (hw : w ≤ 8) (ha : addr.validate f.vars.size = .ok ())
    (room : ∀ next rest after,
      stepStmt c.p c.layout inv.tag f stack s (.load dst w en addr) = .ok (.next next rest after) →
      after.trace.size ≤ c.capacity) :
    Basic c a inv f stack s h rets (.load dst w en addr) := by
  have fits := ctx.fits
  have small := ctx.small
  have localBound : a.base + 2 * f.vars.size ≤ 2^64 := by omega
  have hdefined := defined_eval ctx.locals localBound addr ha
  cases he : eval f.vars addr with
  | error msg =>
    refine Or.inl ⟨msg, ?_, eval_error_ne_fuel he, ?_⟩
    · simp [stepStmt, he, bind, Except.bind]
    · simp only [act, stmtAction, guardsEval, hdefined, he, bind, Except.bind]
      rfl
  | ok x =>
    have read := word_eval ctx.locals localBound addr ha he
    have bounds := eval_inBounds ctx.valid pos read
    cases inside : c.layout.contains x w with
    | false =>
      refine Or.inl ⟨_, ?_, load_oob_ne_fuel x w, ?_⟩
      · simp [stepStmt, he, checkAccess, inside, bind, Except.bind, throw]
        rfl
      · simp only [act, stmtAction, guardsEval, hdefined, he, bounds, inside, bind, Except.bind]
        rfl
    | true =>
      have checked : checkAccess c.layout x w = .ok () := by
        simp [checkAccess, pos, hw, inside]
        rfl
      have output : c.count + 1 + 3 * c.capacity ≤ c.size := Nat.le_add_right _ _
      have count : c.count = c.byteBase + c.layout.totalSize := rfl
      have limit : c.byteBase + c.layout.totalSize < 2^64 := by omega
      have init := eval_initialized en ctx.valid pos ctx.world.bytes limit read inside
      cases loaded : loadBytes s.memory x w en with
      | error msg =>
        refine Or.inl ⟨msg, ?_, loadBytes_error_ne_fuel loaded, ?_⟩
        · simp [stepStmt, he, checked, loaded, bind, Except.bind]
        · simp only [act, stmtAction, guardsEval, hdefined, he, bounds, inside, init, loaded,
            bind, Except.bind]
          rfl
      | ok v =>
        let next := {f with index := f.index + 1, vars := f.vars.set! dst (some v)}
        let after := {s with trace := s.trace.push ⟨inv.tag, .load, x, w, v⟩}
        have step : stepStmt c.p c.layout inv.tag f stack s (.load dst w en addr) =
            .ok (.next next stack after) := by
          simp only [stepStmt, he, checked, loaded, bind, Except.bind]
          rfl
        have space : s.trace.size < c.capacity := by
          apply Nat.lt_of_succ_le
          simpa only [after, Array.size_push] using room _ _ _ step
        have quota := eval_hasRoom ctx.world.trace output small
        have value := eval_loadWord ctx.valid pos ctx.world.bytes limit hw read inside loaded
        obtain ⟨final, write, locals, world, saved⟩ :=
          loadWrites ctx hd ⟨pos, hw⟩ space read value
        refine Or.inr ⟨_, _, final, step, ?_, Array.size_set! _ _ _, locals, world, saved⟩
        simp only [act, stmtAction, guardsEval, hdefined, he, bounds, inside, init, loaded,
          quota, space, decide_true, write, bind, Except.bind]
        rfl

end Silmaril.Proofs.Machine.BNIL.Simulation
