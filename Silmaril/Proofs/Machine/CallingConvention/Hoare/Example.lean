module

public import Silmaril.Machine.CallingConvention.Hoare.Example

/-! # The stack link, procedure obligations and continuation -/

public section

namespace Silmaril.Proofs.Machine.CallingConvention.Hoare.Example

open Silmaril.Machine.CallingConvention.Hoare
open Silmaril.Machine.CallingConvention.Hoare.Example
open Silmaril.Logic.Hoare
open Fragment (Kernel Behavior)
open Typed

theorem entry (n : Nat) : Entry cc view policy (ghost n) (initial n) :=
  ⟨rfl, by decide, by change 12 % 8 = 4; decide, by change 16 % 8 = 0; decide,
    by change 2 ≤ 12; decide, ⟨48, rfl⟩⟩

theorem run_next (f : State → State) (x : State) :
    (call (Kernel.next f)).run x = .done (.inl (finish (f (enter x)))) := by
  change (Behavior.done (.inl (enter x))).andThen
    (fun y => (Behavior.done (.inl (f y))).andThen (fun z => .done (.inl (finish z)))) = _
  simp

theorem run_raise (e : Escape) (x : State) :
    (call (raise e)).run x = .done (.inr e) := by
  change (Behavior.done (.inl (enter x))).andThen
    (fun _ => (Behavior.done (.inr e)).andThen (fun z => .done (.inl (finish z)))) = _
  simp

theorem normal (n : Nat) : Return cc view policy (initial n) (finish (inc (enter (initial n)))) := by
  refine ⟨rfl, rfl, ?_, ?_, fun _ _ => rfl⟩
  · intro r h
    have : r = .saved := List.mem_singleton.mp h
    subst r
    rfl
  · intro r outside
    cases r
    · exact (outside (.inr (.inl (List.mem_singleton.mpr rfl)))).elim
    · rfl
    · exact (outside (.inl rfl)).elim
    · exact (outside (.inr (.inr (.inl rfl)))).elim

theorem total_one {f : Body} {z : State ⊕ Escape} {n : Nat} {q : Caller → Output → Prop}
    (hz : (call f).run (initial n) = .done z) (ok : checkExit cc view policy (initial n) (q (ghost n)) z) :
    Plain.TotalCorrectness L (callers n) f q := by
  apply (total_iff algebra M.eval cc view policy (i := ()) (o := ()) _ f q).mpr
  rintro g rfl
  refine ⟨entry n, ?_⟩
  change ((call f).run (initial n)).all False False _
  rw [hz, Behavior.all_done]
  exact ok

theorem partial_one {f : Body} {z : State ⊕ Escape} {n : Nat} {q : Caller → Output → Prop}
    (hz : (call f).run (initial n) = .done z) (h : Plain.PartialCorrectness L (callers n) f q) :
    checkExit cc view policy (initial n) (q (ghost n)) z := by
  have k := ((partial_iff algebra M.eval cc view policy (i := ()) (o := ()) _ f q).mp h _ rfl).2
  change ((call f).run (initial n)).all False True _ at k
  rw [hz, Behavior.all_done] at k
  exact k

theorem total_increment (n : Nat) : Plain.TotalCorrectness L (callers n) increment spec :=
  total_one (run_next inc _) ⟨normal n, rfl⟩

theorem wrong_pc (n : Nat) (q : Caller → Output → Prop) :
    ¬ Plain.PartialCorrectness L (callers n) corruptLink q := by
  intro h
  have k := (partial_one (run_next _ _) h).1.control
  change some 48 = some 0 at k
  cases k

theorem changed_saved (n : Nat) (q : Caller → Output → Prop) :
    ¬ Plain.PartialCorrectness L (callers n) corruptSaved q := by
  intro h
  have k := (partial_one (run_next _ _) h).1.frame.saved Reg.saved (List.mem_singleton.mpr rfl)
  change 0 = 9 at k
  cases k

theorem total_error (n k : Nat) :
    Plain.TotalCorrectness L (callers n) (raise (error k)) (fun _ z => z = .inr (error k)) :=
  total_one (run_raise _ _) ⟨rfl, rfl⟩

theorem forbidden_cancel (n : Nat) (q : Caller → Output → Prop) :
    ¬ Plain.PartialCorrectness L (callers n) (raise cancel) q :=
  fun h => Label.noConfusion (partial_one (run_raise _ _) h).1

theorem escapes_bypass (e : Escape) (x : State) :
    (followed (raise e)).run x = .done (.inr e) := by
  change ((call (raise e)).run x).andThen sequel.run = _
  rw [run_raise, Behavior.escape]

theorem total_followed (n : Nat) :
    TotalCorrectness M.logic (C.pre (i := ()) (ghost n)) (followed increment) after := by
  let v : M.Post .caller .caller := fun y => {z | z = .inl (inc y)}
  have cont : TotalCorrectness M.logic Set.univ sequel v :=
    (Kernel.total_next _ _ _).mpr (fun _ _ => rfl)
  apply Function.total_callThen C (total_increment n) (g := ghost n) rfl cont
  refine ⟨fun _ => Set.mem_univ _, ?_, ?_⟩
  · intro x y z h hy
    have hx := h.1.before_eq
    change initial n = x at hx
    subst x
    obtain ⟨ret, val⟩ := normal_iff.mp h.2
    change y.value = n + 1 at val
    have pc : y.pc = 48 := Option.some.inj ret.control.symm
    refine ⟨inc y, hy, ?_, pc, ret.frame.saved Reg.saved (List.mem_singleton.mpr rfl)⟩
    change y.value + 1 = n + 2
    rw [val]
  · intro _ _ h
    exact (escape_iff.mp h.2).2.elim

theorem total_fromCaller (n : Nat) :
    TotalCorrectness M.logic ({callerState n} : Set State) fromCaller callerPost := by
  let u : M.Post .caller .callee := fun s => {z | s = callerState n ∧ z = .inl (initial (2 * n))}
  have prep : TotalCorrectness M.logic ({callerState n} : Set State)
      (Kernel.next (S := states) (i := .caller) (j := .callee) setup) u :=
    (Kernel.total_next _ _ _).mpr (fun _ h => ⟨h, by rw [Set.mem_singleton_iff.mp h]; rfl⟩)
  apply Fragment.Rules.total_seq prep (total_followed (2 * n))
  refine ⟨?_, ?_, ?_⟩
  · intro _ y h
    rw [Sum.inl.inj h.2]
    exact entry _
  · rintro s y z ⟨rfl, hy⟩ ok
    have := Sum.inl.inj hy
    subst y
    exact ok
  · intro _ _ h
    cases h.2

theorem alignment_counterexample :
    misaligned.WellFormed ∧ misaligned.EntryAligned 20 ∧ ¬misaligned.CallAligned (20 + misaligned.linkSize) := by
  refine ⟨?_, by change 20 % 16 = 4; decide, by change 24 % 16 ≠ 0; decide⟩
  constructor <;> simp [misaligned, cc]

end Silmaril.Proofs.Machine.CallingConvention.Hoare.Example
