module

public import Silmaril.Machine.MemInterface.Logged.Regions.X86.Defs

/-! # Factor weak requests into independent flushes and a single reply -/

public section

namespace Silmaril.Machine.MemInterface.Logged.Regions.X86.Proofs

open V2.X86 V2.X86.Bridge V2.Free Silmaril.X86.MemoryModel.Tso

variable {Tid Y : Type} [DecidableEq Tid] {s s' : XState Tid} {t : Tid}
  {c : V2.Cmd x86Config} {r : V2.Reply x86Config c}

private theorem weaken (h : issue t c s r s') : xTsoHandler t c s r s' := by
  match c with
  | .read _ 0 _ =>
    match r with
    | .ok _ => exact ⟨h.1, s, s', .refl, h.2, .refl⟩
    | .error () => exact h
  | .write _ 0 _ _ _ => exact ⟨h.1, h.2.1, s, s', .refl, h.2.2, .refl⟩
  | .barrier .mfence => exact ⟨s, s', .refl, h, .refl⟩
  | .read _ (_ + 1) _ | .write _ (_ + 1) _ _ _
  | .barrier .lfence | .barrier .sfence => exact h.elim

private theorem factor (h : xTsoHandler t c s r s') :
    ∃ u v, XFlushes s u ∧ issue t c u r v ∧ XFlushes v s' := by
  match c with
  | .read _ 0 _ =>
    match r with
    | .ok _ =>
      obtain ⟨ok, u, v, pre, load, post⟩ := h
      exact ⟨u, v, pre, ⟨ok, load⟩, post⟩
    | .error () => exact ⟨s, s', .refl, h, .refl⟩
  | .write _ 0 _ _ _ =>
    obtain ⟨ok, rep, u, v, pre, store, post⟩ := h
    exact ⟨u, v, pre, ⟨ok, rep, store⟩, post⟩
  | .barrier .mfence => exact h
  | .read _ (_ + 1) _ | .write _ (_ + 1) _ _ _
  | .barrier .lfence | .barrier .sfence => exact h.elim

theorem flushes (ps : Tid → FreeI x86Interface Y) (h : XFlushes s s') :
    Trace.Runs Independent (ps, s) [] (ps, s') := by
  induction h with
  | refl => exact .refl _
  | tail _ edge ih => exact ih.append (.single (.internal edge))

variable {x y : (Tid → FreeI x86Interface Y) × XState Tid} {es : List (Tid × Exchange x86Interface)}

theorem runs_iff : Trace.Runs Independent x es y ↔ Trace.Runs Weak x es y := by
  constructor
  · intro run
    induction run with
    | refl => exact .refl _
    | cons step _ ih =>
      cases step with
      | internal h => exact .cons (.internal h) ih
      | request edge =>
        cases edge with
        | reply pending h => exact .cons (.request (.reply pending (weaken h))) ih
  · intro run
    induction run with
    | refl => exact .refl _
    | cons step _ ih =>
      cases step with
      | internal h => exact .cons (.internal h) ih
      | request edge =>
        cases edge with
        | @reply ps t c k s r s' pending h =>
          obtain ⟨u, v, pre, reply, post⟩ := factor h
          exact (flushes ps pre).append (.cons (.request (.reply pending reply))
            ((flushes (Function.update ps t (k r)) post).append ih))

end Silmaril.Machine.MemInterface.Logged.Regions.X86.Proofs
