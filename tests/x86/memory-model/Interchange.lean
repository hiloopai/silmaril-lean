module

import Silmaril.X86.MemoryModel.Interchange.Thms
import Silmaril.X86.MemoryModel.Lattice.Thms
import Silmaril.X86.MemoryModel.Tso.Thms

namespace Silmaril.X86.MemoryModel.Interchange.Assessment

open Silmaril.Memory (shuffles)
open Silmaril.X86.MemoryModel.Axiomatic

section TSO

open Tso (XEvent XState XWeakStep XFlushes xembed writeMem)
open Tso.Litmus (xinitial zeroMem)

private def exchange : XEvent Bool := .rmw false 0 [0] [1]
private def readZero : XEvent Bool := .load true 0 [0]
private def readOne : XEvent Bool := .load true 0 [1]
private def updated : Tso.Mem := writeMem zeroMem 0 [1]

private theorem no_flush_from_embed {m : Tso.Mem} {s : XState Bool}
    (h : XFlushes (xembed m) s) : s = xembed m := by
  induction h with
  | refl => rfl
  | tail _ flush ih =>
    subst ih
    cases flush with
    | head _ _ _ _ oldest => cases oldest

/-- Staging excludes the second lane's zero read, which the independent lanes admit. -/
theorem tso_read_zero_strict :
    Interleaved XWeakStep xinitial [exchange] [readZero] (xembed updated) ∧
    ¬ (∃ s, Staged XWeakStep xinitial [exchange] [] [] [readZero] s) := by
  constructor
  · refine ⟨[readZero, exchange], ?_, ?_⟩
    · rw [shuffles.eq_3, shuffles.eq_1, shuffles.eq_2]
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · simp
    · exact Tso.of_sc_x (.cons (.load _ _ _ _ rfl) (.cons (.rmw _ _ _ _ _ rfl rfl) (.nil _)))
  · rintro ⟨_, middle, hfirst, hsecond⟩
    have first := interleaved_nil_right.mp hfirst
    have second := interleaved_nil_left.mp hsecond
    cases first with
    | cons rmw done =>
      cases done
      obtain ⟨before, after, pre, step, post⟩ := rmw
      rw [show before = xinitial from no_flush_from_embed pre] at step
      have hafter := (Tso.rmw_atomic.mp step).2.2.2
      rw [show after = xembed updated from hafter] at post
      rw [no_flush_from_embed post] at second
      cases second with
      | cons load _ =>
        obtain ⟨before, _, pre, step, _⟩ := load
        rw [no_flush_from_embed pre] at step
        cases step with
        | load _ _ _ h => cases h

/-- The staged schedule executes when the second lane reads one. -/
theorem tso_staged_read_one :
    Staged XWeakStep xinitial [exchange] [] [] [readOne] (xembed updated) :=
  ⟨xembed updated,
    interleaved_nil_right.mpr (Tso.of_sc_x (.cons (.rmw _ _ _ _ _ rfl rfl) (.nil _))),
    interleaved_nil_left.mpr (Tso.of_sc_x (.cons (.load _ _ _ _ rfl) (.nil _)))⟩

end TSO

section RA

open Silmaril.X86.Concurrency.Cir (Prog)
open _root_.Silmaril.X86.MemoryModel.Litmus (AxReach finalAx units mkExec)

private def twoWrites : Prog :=
  ⟨[⟨"x", 0, 1, 0⟩], [⟨.store .rel 1 .wb (.lit 0) (.lit 1), false⟩,
                        ⟨.store .rel 1 .wb (.lit 0) (.lit 2), false⟩]⟩

private def traces : List Litmus.XTrace := (twoWrites.traces []).flatten
private def evs : List Ev := (units traces).map Prod.fst
private def forward : Exec := mkExec evs [] [] [((0, 1), [0, 1])]
private def backward : Exec := mkExec evs [] [] [((0, 1), [1, 0])]

private theorem matches_traces {trs : List Litmus.XTrace}
    (ht : List.Forall₂ (· ∈ ·) trs (twoWrites.traces [])) : trs = traces := by
  obtain ⟨_, tail, h0, htail, rfl⟩ := List.forall₂_cons_right_iff.mp ht
  obtain ⟨_, rest, h1, hrest, heq⟩ := List.forall₂_cons_right_iff.mp htail
  subst tail
  obtain rfl := List.mem_singleton.mp h0
  obtain rfl := List.mem_singleton.mp h1
  have hr : rest = [] := List.forall₂_nil_right_iff.mp hrest
  subst rest
  rfl

private theorem noTwo_of_ra {x : Exec} (h : x.Ra)
    (a b : Fin x.n) (hab : x.com a b = true) (hba : x.com b a = true) : False := by
  have inUniproc (i j : Fin x.n) (hij : x.com i j = true) : x.uniproc.Holds i j := by
    have hsm : x.sm j j = true := by simp [Exec.sm]
    have hjs : j ∈ List.finRange x.n := List.mem_finRange j
    have hseq : (x.com.seq x.sm) i j = true :=
      List.any_eq_true.mpr ⟨j, hjs, by simp [hij, hsm]⟩
    exact by simp [BRel.Holds, Exec.uniproc, BRel.union, hseq]
  exact h.2.1 a ((Relation.TransGen.single (inUniproc a b hab)).tail (inUniproc b a hba))

private theorem reaches (x : Exec) (he : x.evs = evs) (hp : x.rmw = [])
    (hw : x.Wf = true) {M : Exec → Prop} (hM : M x) :
    AxReach twoWrites.memTest (twoWrites.traces []) M (finalAx twoWrites.memTest traces x) := by
  refine ⟨traces, ?_, x, he, ?_, hw, ?_, hM, rfl⟩
  · exact .cons List.mem_cons_self (.cons List.mem_cons_self .nil)
  · exact hp.trans (by rfl)
  · intro r hr hread
    have hlen : evs.length = 2 := rfl
    have hr' : r < 2 := by simpa [Exec.n, he, hlen] using hr
    have hcases : r = 0 ∨ r = 1 := by omega
    rcases hcases with rfl | rfl <;> rw [Exec.evN, he] at hread <;> cases hread

private theorem backward_rejected {x : Exec} (h : RaStaged Ev.tid x)
    (agree : Litmus.Agrees x backward) : False := by
  have n : x.n = 2 := congrArg List.length agree.evs
  let a : Fin x.n := ⟨0, by omega⟩
  let b : Fin x.n := ⟨1, by omega⟩
  have ea : x.ev a = backward.ev ⟨0, by decide⟩ := by simp [Exec.ev, agree.evs, a]
  have eb : x.ev b = backward.ev ⟨1, by decide⟩ := by simp [Exec.ev, agree.evs, b]
  have ordered : Ev.tid (x.ev a) < Ev.tid (x.ev b) := by rw [ea, eb]; decide
  have hco : x.co 0 = [1, 0] := agree.co 0 (by rw [Exec.touched, agree.evs]; decide)
  have hrev : x.coR b a = true := by
    unfold Exec.coR
    rw [eb, ea]
    change (true && true && ((true && before (x.co 0) 1 0) || false)) = true
    rw [hco]
    rfl
  have hcom : x.com b a = true := by simp [Exec.com, BRel.union, hrev]
  have hstage := h.2.2.2 a b (Relation.TransGen.single (by
    simp [BRel.Holds, BRel.union, ordered]))
  rw [hcom] at hstage
  contradiction

/-- The earlier writer can be coherence-last in RA. With explicit phase edges,
every execution of the same fixed CIR trace set ends with byte 2. -/
theorem ra_final_byte_strict :
    (∃ f, AxReach twoWrites.memTest (twoWrites.traces []) Exec.Ra f ∧ f.mem 0 = some 1) ∧
    (∀ f, AxReach twoWrites.memTest (twoWrites.traces []) (RaStaged Ev.tid) f → f.mem 0 = some 2) := by
  constructor
  · refine ⟨_, reaches backward rfl rfl (by decide) (Lattice.sc_le_ra _ (show backward.Sc by decide)), rfl⟩
  · rintro f ⟨trs, ht, x, he, hr, hw, hreads, hs, rfl⟩
    obtain rfl := matches_traces ht
    obtain ⟨y, hy, ha⟩ := Litmus.candidates_complete twoWrites.memTest (by decide) he hr hw
      hreads (noTwo_of_ra (raStaged_le_ra Ev.tid x hs))
    change y ∈ [forward, backward] at hy
    simp at hy
    rcases hy with rfl | rfl
    · rw [ha.models.2.2.2.2.2 _ _]
      rfl
    · exact (backward_rejected hs ha).elim

/-- The restriction has a witness with byte 2. -/
theorem ra_staged_some :
    ∃ f, AxReach twoWrites.memTest (twoWrites.traces []) (RaStaged Ev.tid) f ∧ f.mem 0 = some 2 := by
  let edges : BRel forward.n := forward.thinAir.union
    (fun a b => decide (Ev.tid (forward.ev a) < Ev.tid (forward.ev b)))
  have increasing : ∀ a b : Fin forward.n, edges a b = true → a.val < b.val := by decide
  have safe : ∀ a b : Fin forward.n, a.val < b.val → forward.com b a = false := by decide
  have ordered {a b : Fin forward.n} (h : Relation.TransGen edges.Holds a b) :
      a.val < b.val := by
    induction h with
    | single h => exact increasing _ _ h
    | tail _ h ih => exact Nat.lt_trans ih (increasing _ _ h)
  have hra : forward.Ra := Lattice.sc_le_ra _ (show forward.Sc by decide)
  have h : RaStaged Ev.tid forward :=
    ⟨hra.1, hra.2.1, fun a h => (Nat.lt_irrefl a.val) (ordered h), fun a b h => safe a b (ordered h)⟩
  exact ⟨_, reaches forward rfl rfl (by decide) h, rfl⟩

end RA

#print axioms Interleaved
#print axioms Staged
#print axioms RaStaged
#print axioms execution_append_iff
#print axioms exists_interleaved_iff_concurrent
#print axioms staged_interleaved
#print axioms interleaved_nil_left
#print axioms interleaved_nil_right
#print axioms raStaged_le_ra
#print axioms raStaged_iff_of_hb
#print axioms raStaged_constant_iff
#print axioms axReach_raStaged_ra
#print axioms axReach_tso_ra
#print axioms run_explains_ra_paired
#print axioms tso_read_zero_strict
#print axioms tso_staged_read_one
#print axioms ra_final_byte_strict
#print axioms ra_staged_some

end Silmaril.X86.MemoryModel.Interchange.Assessment
