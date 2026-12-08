module

public import Silmaril.Proofs.Machine.BNIL.Action
public import Silmaril.Proofs.Machine.BNIL.Expr
public import Silmaril.Proofs.Machine.BNIL.Memory

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.Simulation

open Silmaril.Machine.BNIL VeIR.Plan

variable {c : Config} {a : Site} {inv : Invocation} {f : Frame} {stack : Stack}
  {s : State} {h : Heap} {rets : List UInt64} {w : Nat} {en : Endian} {addr value : Expr}

/-- The byte writes occupy the snapshot, and the event writes the next triple
    in the trace. The jump reads all its operands from the same pre-state. -/
private theorem store_commit (ctx : Context c a inv f s h rets) (endian : Endian)
    (pos : 0 < w) (hw : w ≤ 8) {address data : Word} {p v : UInt64}
    (ha : address.eval h = .ok p) (hv : data.eval h = .ok v)
    (inside : c.layout.contains p w = true) (room : s.trace.size < c.capacity) :
    ∃ after, evalWrites c.size h h
        (storeWord c.layout c.byteBase w endian address data ++
          record c.count a.inv .store w address data) = .ok after ∧
      World c after ⟨storeBytes s.memory p w endian v,
        s.trace.push ⟨inv.tag, .store, p, w, v⟩⟩ rets ∧
      Unchanged h after c.byteBase c.output := by
  have small := ctx.small
  have output : c.output ≤ c.size := Nat.le_trans ctx.lo (by have := ctx.fits; omega)
  have count : c.count ≤ c.output := by unfold Config.output; omega
  have fits : c.byteBase + c.layout.totalSize ≤ c.size := Nat.le_trans count output
  obtain ⟨mid, store, bytes, left⟩ :=
    eval_storeWord endian ctx.valid pos ctx.world.bytes fits (by omega) hw ha hv inside
  change Unchanged h mid c.byteBase c.count at left
  have trace : TraceAt mid c.count c.capacity c.calls s.trace :=
    ctx.world.trace.congr (fun _ lo _ => left _ (.inr lo))
  have index := (List.getElem?_eq_some_iff.mp ctx.installed).choose
  obtain ⟨after, logWrites, log, right⟩ := record_sound .store trace
    ctx.world.trace.count_eq room output small ctx.installed (Nat.lt_trans index ctx.calls)
    ⟨pos, hw⟩ ha hv
  change Unchanged mid after c.count c.output at right
  have lower : c.byteBase ≤ c.count := Nat.le_add_right _ _
  have stable : Unchanged h after c.byteBase c.output := by
    intro j outside
    exact (right j (by omega)).trans (left j (by omega))
  refine ⟨after, ?_, ⟨?_, ?_, ?_, log⟩, stable⟩
  · rw [evalWrites_append, store]
    exact logWrites
  · exact (stable 0 (.inl (by unfold Config.byteBase; omega))).trans ctx.world.flag
  · intro i x hx
    have hi := (List.getElem?_eq_some_iff.mp hx).choose
    rw [ctx.length] at hi
    exact (stable _ (.inl (by unfold Config.byteBase; omega))).trans (ctx.world.results i x hx)
  · intro i b hb
    have hi := (List.getElem?_eq_some_iff.mp hb).choose
    rw [expectedSnapshot_length] at hi
    exact (right _ (.inl (by unfold Config.count; omega))).trans (bytes i b hb)

private theorem outside_error (p : UInt64) (width : Nat) :
    s!"out-of-bounds access at {p} width {width}" ≠ "instruction budget exhausted" := by
  intro eq
  have heads := congrArg (fun t : String => t.toList.head?) eq
  simp only [toString, String.toList_append] at heads
  rw [show "out-of-bounds access at ".toList = 'o' :: "ut-of-bounds access at ".toList by decide,
    List.cons_append, List.cons_append, List.cons_append, List.head?_cons] at heads
  exact (by decide : some 'o' ≠ "instruction budget exhausted".toList.head?) heads

/-- The address is evaluated and checked before evaluating the payload.
    A failing guard reaches the trap block without modifying any cell. -/
theorem basic_store (ctx : Context c a inv f s h rets) (pos : 0 < w) (hw : w ≤ 8)
    (ha : addr.validate f.vars.size = .ok ()) (hv : value.validate f.vars.size = .ok ())
    (room : ∀ next rest after, stepStmt c.p c.layout inv.tag f stack s (.store w en addr value) =
        .ok (.next next rest after) → after.trace.size ≤ c.capacity) :
    Basic c a inv f stack s h rets (.store w en addr value) := by
  have bound : a.base + 2 * f.vars.size ≤ 2^64 := by
    have := ctx.small
    have := ctx.fits
    omega
  have guardAddr := defined_eval ctx.locals bound addr ha
  cases hp : eval f.vars addr with
  | error msg =>
    refine .inl ⟨msg, ?_, eval_error_ne_fuel hp, ?_⟩
    · simp only [stepStmt, hp]
      rfl
    · simp only [act, stmtAction, guardsEval, guardAddr, hp]
      rfl
  | ok p =>
    have address := word_eval ctx.locals bound addr ha hp
    have guardBounds := eval_inBounds ctx.valid pos address
    cases inside : c.layout.contains p w with
    | false =>
      refine .inl ⟨_, ?_, outside_error p w, ?_⟩
      · simp only [stepStmt, hp, bind, Except.bind, checkAccess, inside, Bool.and_false,
          Bool.false_eq_true, ite_false]
        rfl
      · simp only [act, stmtAction, guardsEval, guardAddr, hp, guardBounds, inside]
        rfl
    | true =>
      have access : checkAccess c.layout p w = .ok () := by
        simp [checkAccess, pos, hw, inside, pure, Except.pure]
      have guardValue := defined_eval ctx.locals bound value hv
      cases hx : eval f.vars value with
      | error msg =>
        refine .inl ⟨msg, ?_, eval_error_ne_fuel hx, ?_⟩
        · simp only [stepStmt, hp, access, hx, bind, Except.bind]
        · simp only [act, stmtAction, guardsEval, guardAddr, hp, guardBounds, inside, guardValue, hx]
          rfl
      | ok x =>
        let v := mask (8 * w) x
        let after : State := ⟨storeBytes s.memory p w en v, s.trace.push ⟨inv.tag, .store, p, w, v⟩⟩
        have next : stepStmt c.p c.layout inv.tag f stack s (.store w en addr value) =
            .ok (.next {f with index := f.index + 1} stack after) := by
          simp only [stepStmt, hp, access, hx, bind, Except.bind]
          rfl
        have space : s.trace.size < c.capacity := by
          have limit := room _ _ _ next
          simp only [after, Array.size_push] at limit
          omega
        have output : c.output ≤ c.size := Nat.le_trans ctx.lo (by have := ctx.fits; omega)
        have guardRoom := eval_hasRoom ctx.world.trace output ctx.small
        rw [decide_eq_true space] at guardRoom
        have data := payload_eval ctx.locals bound w value hv hx
        obtain ⟨h', writes, world, stable⟩ :=
          store_commit ctx en pos hw address data inside space
        refine .inr ⟨f.vars, after, h', next, ?_, rfl, ?_, world,
          fun i hi _ => stable i (.inr hi)⟩
        · simp only [act, stmtAction, guardsEval, guardAddr, hp, guardBounds, inside, guardValue, hx,
            guardRoom, writes]
          rfl
        · exact ctx.locals.congr (fun i lo _ => stable i (.inr (Nat.le_trans ctx.lo lo)))

end Silmaril.Proofs.Machine.BNIL.Simulation
