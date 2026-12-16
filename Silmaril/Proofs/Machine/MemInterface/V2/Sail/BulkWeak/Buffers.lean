module

public import Silmaril.Machine.MemInterface.V2.Sail.BulkWeak.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.BulkWeak.Loop
import Silmaril.X86.MemoryModel.Tso.Thms

/-! # Flushes preserve the issuer's forwarded bytes when peers cannot write them -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.BulkWeak.Proofs

open Silmaril.X86.MemoryModel.Tso V2.X86

variable {T : Type} [DecidableEq T] {R : Region} {t : T} {s u : XState T}

theorem weak {c : x86Interface.Cmd} {r : x86Interface.Reply c} {e : XEvent T}
    (act : Control.tso t c r e s u) : XWeakStep s e u := by
  obtain ⟨obs, step⟩ := act
  cases obs with
  | load => exact step.2
  | store => exact step.2.2
  | fence => exact step

private theorem flush (h : XFlush s u) (hs : Clear R t s) :
    Clear R t u ∧ Agree R (viewMem u t) (viewMem s t) := by
  cases h with
  | head j a bs rest oldest =>
    constructor
    · intro k ne w hw
      apply hs k ne w
      by_cases eq : k = j
      · subst k
        simp only [Function.update_self] at hw
        rw [oldest]; exact List.mem_cons_of_mem _ hw
      · simpa [Function.update_of_ne eq] using hw
    · intro x hx
      by_cases eq : t = j
      · subst j
        simp [viewMem, writeMem, oldest, readBufByte, Option.or_assoc]
      · have off := hs j (Ne.symm eq) (a,bs) (by rw [oldest]; simp) x hx
        have miss := (RA.entry_none a bs x).mpr off
        simp [viewMem, writeMem, Function.update_of_ne eq, miss]

private theorem flushes (h : XFlushes s u) (hs : Clear R t s) :
    Clear R t u ∧ Agree R (viewMem u t) (viewMem s t) :=
  closure (heap := fun v => viewMem v t) (rel := XFlush) flush h hs

private theorem appended (x a : Nat) (bs : List Byte) (ws : List (Nat × List Byte)) :
    readBufByte x (ws ++ [(a,bs)]) = (entryByte a bs x).or (readBufByte x ws) := by
  induction ws with
  | nil => simp [readBufByte]
  | cons w ws ih => cases w; simp [readBufByte, ih, Option.or_assoc]

private theorem forward (s : XState T) (t : T) (a : Nat) (bs : List Byte) :
    viewMem (enqueue s t a bs) t = writeMem (viewMem s t) a bs := by
  funext x
  simp [viewMem, enqueue, appended, writeMem, Option.or_assoc]

private theorem queue {j : T} {a : Nat} {bs : List Byte}
    (hs : Clear R t s) (allow : j ≠ t → Away R (.store j a bs)) :
    Clear R t (enqueue s j a bs) := by
  intro k ne w hw
  by_cases eq : k = j
  · subst k
    simp only [enqueue, Function.update_self, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · exact hs j ne _ hw
    · exact allow ne
  · exact hs k ne _ (by simpa [enqueue, Function.update_of_ne eq] using hw)

private theorem peer {e : XEvent T} (h : XStep s e u) (ne : e.thread ≠ t)
    (away : Away R e) (hs : Clear R t s) :
    Clear R t u ∧ Agree R (viewMem u t) (viewMem s t) := by
  cases h with
  | load | fence => exact ⟨hs, fun _ _ => rfl⟩
  | store j a bs =>
    refine ⟨queue hs (fun _ => away), ?_⟩
    change j ≠ t at ne
    intro x _
    simp [viewMem, enqueue, Function.update_of_ne ne.symm]
  | rmw => exact away.elim

private theorem laws (R : Region) (t : T) :
    Laws Control.tso XFlush R t (Clear R t) (fun v => viewMem v t) where
  frame := by
    rintro s u (h | ⟨j, c, r, e, ne, away, act⟩) hs
    · exact flush h hs
    · have thread : e.thread = j := by cases act.1 <;> rfl
      obtain ⟨v, w, pre, step, post⟩ := weak act
      obtain ⟨hv, ev⟩ := flushes pre hs
      obtain ⟨hw, ew⟩ := peer step (thread.trans_ne ne) away hv
      obtain ⟨hu, eu⟩ := flushes post hw
      exact ⟨hu, agree_trans eu (agree_trans ew ev)⟩
  read := by
    intro a b s u ha act hs
    obtain ⟨v, w, pre, step, post⟩ := weak act
    obtain ⟨hv, ev⟩ := flushes pre hs
    cases step with
    | load _ _ _ data =>
      obtain ⟨hu, eu⟩ := flushes post hv
      exact ⟨hu, agree_trans eu ev, (ev a ha).symm.trans (single_read data)⟩
  write := by
    intro a b s u _ act hs
    obtain ⟨v, w, pre, step, post⟩ := weak act
    obtain ⟨hv, ev⟩ := flushes pre hs
    cases step
    obtain ⟨hu, eu⟩ := flushes post (queue hv (fun ne => (ne rfl).elim))
    rw [forward] at eu
    refine ⟨hu, agree_trans eu ?_⟩
    intro x hx
    simp only [writeMem, ev x hx]

theorem tso_returns {c : Bulk.Call} {policy : T → Mem → Bulk.Policy}
    (cover : Covers R c) (clear : Clear R t s)
    (guard : Bulk.Allowed (Bulk.SC.checked (policy t (viewMem s t)) (viewMem s t)) c)
    (run : TsoRun R t c s u) :
    Clear R t u ∧ Returns R policy t c (viewMem s t) (viewMem u t) := by
  obtain ⟨good, eq⟩ := sound (laws R t) cover run clear
  exact ⟨good, returns guard eq⟩

omit [DecidableEq T] in
theorem drained (empty : s.buffer t = []) : viewMem s t = s.memory := by
  funext x
  simp [viewMem, empty, readBufByte]

theorem tso_fenced {v : XState T} {c : Bulk.Call} {policy : T → Mem → Bulk.Policy}
    (cover : Covers R c) (clear : Clear R t s)
    (guard : Bulk.Allowed (Bulk.SC.checked (policy t (viewMem s t)) (viewMem s t)) c)
    (run : TsoRun R t c s u) (fence : Control.tso t (.barrier .mfence) () (.fence t) u v) :
    v.buffer t = [] ∧ Clear R t v ∧ Returns R policy t c (viewMem s t) v.memory := by
  obtain ⟨cu, h, ok, eq⟩ := tso_returns cover clear guard run
  have empty := weak_mfence_empty (weak fence)
  obtain ⟨a, b, before, step, after⟩ := weak fence
  cases step
  obtain ⟨cv, ev⟩ := flushes (before.trans after) cu
  rw [drained empty] at ev
  exact ⟨empty, cv, h, ok, agree_trans ev eq⟩

end Silmaril.Machine.MemInterface.V2.Sail.BulkWeak.Proofs
