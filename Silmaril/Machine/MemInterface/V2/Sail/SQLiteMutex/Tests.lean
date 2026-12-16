module

import Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex.Dialect.Thms

/-! # Executable lifetime, contention and mixed SSA examples -/

namespace Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex

open V2.X86 Silmaril.X86.MemoryModel.Tso

private def real := Mode.locking true
private def s0 := initial (T := Nat)
private def p : Handle := some 12

/-- Run a fixed finite schedule, preserving the reason for non-completion. -/
private def play (s : State Nat) : List (Nat × Op) → Except String (List (Option Mutex.Op))
  | [] => .ok []
  | (t, c) :: cs =>
    match step real true s t c with
    | .blocked => .error "blocked"
    | .ub f => .error (reprStr f)
    | .error e => .error (reprStr e)
    | .done _ d => (play d.apply cs).map (List.cons d.edge)

private def handoff : List (Nat × Op) :=
  [(0, .alloc 1), (0, .enter p), (0, .attempt p), (0, .leave p),
   (1, .attempt p), (0, .leave p), (1, .enter p), (1, .leave p), (1, .free p)]

example : play s0 handoff = .ok
  [none, some (.lock 12), none, none, none, some (.unlock 12),
   some (.lock 12), some (.unlock 12), none] := rfl

private def dyn (recursive : Bool) := (Edit.create (s := s0) (t := 0) recursive rfl).apply
private def held (recursive : Bool) :=
  (Edit.acquire (s := dyn recursive) (t := 0) 12 (.dynamic recursive) rfl).apply
private def dead := (Edit.retire (s := dyn false) (t := 0) 12 false rfl).apply
private def call := step (T := Nat) real true

example : call s0 0 (.alloc 0) = .done p (.create false rfl) := rfl
example : call dead 0 (.alloc 1) = .done (some 13) (.create true rfl) := rfl
example : call s0 0 (.alloc 13) = .done (some 11) .keep := rfl
example : call s0 0 (.alloc (-1)) = .error .invalidId := rfl
example : call s0 0 (.alloc 14) = .error .invalidId := rfl
example : step real false s0 0 (.alloc 0) = .done none .keep := rfl
example : step real false s0 0 (.alloc 2) = .done none .keep := rfl

example : call (held true) 0 (.attempt p) = .done .ok (.depth 12 0 1 rfl) := rfl
example : call (held true) 1 (.attempt p) = .done .busy .keep := rfl
example : call (held true) 1 (.enter p) = .blocked := rfl
example : call (held false) 0 (.enter p) = .ub .reentry := rfl
example : call (held false) 0 (.attempt p) = .ub .reentry := rfl
example : call (held true) 1 (.leave p) = .ub .nonOwner := rfl
example : call (dyn false) 0 (.leave p) = .ub .nonOwner := rfl
example : call (held true) 0 (.free p) = .ub .heldFree := rfl
example : call s0 0 (.free (some 0)) = .ub .staticFree := rfl
example : call dead 0 (.enter p) = .ub .stale := rfl
example : call dead 0 (.free p) = .ub .stale := rfl

example : call s0 0 (.enter none) = .done () .keep := rfl
example : call s0 0 (.leave none) = .done () .keep := rfl
example : call s0 0 (.free none) = .done () .keep := rfl
example : step (.locking false) true s0 0 (.attempt none) = .done .ok .keep := rfl
example : step (.locking false) true s0 0 (.attempt (some 0)) = .done .busy .keep := rfl
example : step .noop true s0 0 (.alloc 1) = .done (some 8) .keep := rfl
example : step .noop true s0 1 (.attempt (some 8)) = .done .ok .keep := rfl
example : step .omitted true s0 0 (.enter none) = .error .missingSymbol := rfl

example (s : XState Nat) (u : Joint (XState Nat) Nat Unit) (pending : s.buffer 0 ≠ []) :
    ¬ (tso real).extra 0 (.leave p) () ⟨0, .leave p, (), some (.unlock 12)⟩
      (s, held true, ()) u := by
  rintro ⟨_, d, _, h, _, hv⟩
  have he := congrArg Event.edge h
  change some (Mutex.Op.unlock 12) = d.edge at he
  rw [← he] at hv
  exact pending hv.1

/-- Detect overlap even when the request starts outside the reservation. -/
private def wr : x86Interface.Cmd := .write 2 0 ⟨writeAcc, 7#64, ()⟩ (fun _ => 9) Fin.elim0

example : overlaps (fun _ x => x = 8) s0 wr := ⟨8, by decide, rfl⟩
example : ¬ overlaps (fun _ x => x = 9) s0 wr := by
  rintro ⟨x, hx, rfl⟩
  exact (by decide : ¬ RA.InSpan 7 2 9) hx

private def writer : Control.Program interface Nat Unit where
  silent _ _ _ := False
  issue _ _ c _ _ := c = .inl wr

/-- A reserved byte makes this very first offer undefined, even if
the proposed final observation cannot arise by executing the store. -/
example (m : Mem) (es : List (XEvent Nat ⊕ Event Nat)) (z : Joint Mem Nat Unit) :
    checked real ⟨Mem, Control.sc, Control.noEnv⟩ Mutex.scSync
      (overlaps (fun _ x => x = 8)) .conflict writer ((), m, s0, ()) es ((), z) := by
  left
  refine ⟨[], (), (m, s0, ()), ⟨[], .refl, rfl⟩, rfl, .inl (.inl ?_)⟩
  exact ⟨0, wr, .ok (), (), rfl, 8, by decide, rfl⟩

open Dialect Silmaril.SSA.SimpleProfiles

example : sequential.encode (some (2^64 - 1)) = none := by decide
example : (lower sequential .alloc (0xffffffff#32, ())).cmd = .inr (.alloc (-1)) := rfl
example : (lower sequential .attempt (0#64, ())).result .busy = some 5#32 := rfl
example : (lower sequential .load (9#64, ())).result (.error ()) = none := rfl

/-- Allocate a FAST mutex, enter, store the byte, leave, and free.
The handle is the newest binder after allocation and shifts at each let. -/
private def wrapped : Body dialect .imp ⟨[.ptr, .i8], none⟩ where
  term :=
    .let_ (.eop Prim.alloc (.pair (literal .i32 0#32) .unit))
    (.let_ (.eop Prim.enter (.pair (.var .z) .unit))
    (.let_ (.eop Prim.store (.pair (.var (.s (.s .z))) (.pair (.var (.s (.s (.s .z)))) .unit)))
    (.let_ (.eop Prim.leave (.pair (.var (.s (.s .z))) .unit))
      (.eop (S := dialect.ssa) Prim.free (.pair (.var (.s (.s (.s .z)))) .unit)))))
  finite := by repeat' constructor

private def word : List (XEvent Nat ⊕ Event Nat) :=
  [.inr ⟨0, .alloc 0, p, none⟩, .inr ⟨0, .enter p, (), some (.lock 12)⟩,
   .inl (.store 0 13 [7]), .inr ⟨0, .leave p, (), some (.unlock 12)⟩,
   .inr ⟨0, .free p, (), none⟩]

private def released := (Edit.release (s := held false) (t := 0) 12 (.dynamic false) rfl).apply
private def retired := (Edit.retire (s := released) (t := 0) 12 false rfl).apply

/-- Pointer bits 13 name both the ordinary byte and the ghost handle.
The byte store has no effect on lock ownership in this representation. -/
example (m : Mem) :
    Visible.Runs ((program (lower sequential) 0).run (sc real).handle (sc real).base.env)
      (wrapped.tree (13#64, 7#8, ()), m, s0, ()) word (.done (), writeMem m 13 [7], retired, ()) := by
  apply eval_iff.mp
  refine .ask (r := p) (u := (m, dyn false, ())) ⟨true, .create false rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ?_
  refine .ask (r := ()) (u := (m, held false, ())) ⟨true, .acquire 12 (.dynamic false) rfl, rfl, rfl, rfl, rfl⟩ rfl ?_
  refine .ask (r := Except.ok (ε := Unit) ()) (u := (writeMem m 13 [7], held false, ()))
    ⟨⟨.store 1 _ rfl _ _, rfl, rfl, rfl⟩, rfl⟩ rfl ?_
  refine .ask (r := ()) (u := (writeMem m 13 [7], released, ()))
    ⟨true, .release 12 (.dynamic false) rfl, rfl, rfl, rfl, rfl⟩ rfl ?_
  exact .ask (r := ()) (u := (writeMem m 13 [7], retired, ()))
    ⟨true, .retire 12 false rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (.done ..)

end Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex
