module

public import Silmaril.Proofs.Computability.CappedSpace.NativeController.Blocks
public import Silmaril.Computability.CappedSpace.TapeWindow.Thms

public section

namespace Silmaril.Proofs.Computability.CappedSpace.NativeController

open Silmaril.Computability
open Silmaril.Computability.CappedSpace
open Silmaril.Computability.CappedSpace.NativeController
open Silmaril.Semantics.Operational (StepsN)

@[expose] def reference (m : Simulator) (accept : Bool → Bool) (q p a b : Bool) (word : Word) : Bool :=
  (TapeWindow.machine simulationWindow m accept).simulate 0 (some (simulated q p a b)) word.val

private theorem in_cap (m : Simulator) (accept : Bool → Bool) (c : TapeWindow.Config simulationWindow Bool Bool) :
    (TapeWindow.machine simulationWindow m accept).space (some c) ≤ 0 := Nat.le_refl 0

private theorem preflight (m : Simulator) (accept : Bool → Bool) (q p a b : Bool) (word : Word) :
    Edge (machine m accept) (ready q p a b word)
      (match m.transition q (if p then b else a) with
       | none => stopped (accept q) p a b word
       | some i => if i.move = inward p then blockStart p a b i.write i.target word else stopped false p a b word) := by
  have state : (ready q p a b word).state = .ready q p := rfl
  have read : (ready q p a b word).cells[(ready q p a b word).head.val].2 = if p then b else a := by
    cases p <;> rfl
  have arrival : physicalWindow.index?
    (TapeWindow.moveHead .left (physicalWindow.position (ready q p a b word).head)) =
      some (stopped false p a b word).head := by cases p <;> rfl
  unfold Edge TapeWindow.step
  simp only [state, machine, read]
  cases m.transition q (if p then b else a) with
  | none =>
    simp only [Option.map_some, arrival, Vector.set_getElem_self]
    rfl
  | some i =>
    by_cases valid : i.move = inward p
    · simp only [ite_eq_left valid, Option.map_some, arrival, Vector.set_getElem_self]
      rfl
    · simp only [ite_eq_right valid, Option.map_some, arrival, Vector.set_getElem_self]
      rfl

private theorem logical_step (m : Simulator) (q p a b : Bool) :
    TapeWindow.step simulationWindow m (simulated q p a b) =
      (m.transition q (if p then b else a)).map fun i =>
        if i.move = inward p then some (simulated i.target (!p) (if p then a else i.write) (if p then i.write else b))
        else none := by
  have state : (simulated q p a b).state = q := rfl
  have read : (simulated q p a b).cells[(simulated q p a b).head.val] = if p then b else a := by
    cases p <;> rfl
  unfold TapeWindow.step
  rw [state, read]
  cases m.transition q (if p then b else a) with
  | none => rfl
  | some i =>
    obtain ⟨write, direction, target⟩ := i
    cases p <;> cases direction <;> rfl

private theorem ref_halt {m : Simulator} (accept : Bool → Bool) {q p a b : Bool} (word : Word)
    (selected : m.transition q (if p then b else a) = none) : reference m accept q p a b word = accept q := by
  have edge : (TapeWindow.machine simulationWindow m accept).step (some (simulated q p a b)) = none := by
    unfold TapeWindow.machine
    change TapeWindow.step simulationWindow m (simulated q p a b) = none
    rw [logical_step, selected]
    rfl
  rw [reference, Machine.simulate, ite_eq_left (in_cap m accept _), edge]
  rfl

private theorem ref_edge {m : Simulator} (accept : Bool → Bool) {q p a b : Bool} {i : BusyBeaver.Instruction Bool Bool}
    (selected : m.transition q (if p then b else a) = some i) :
    (TapeWindow.machine simulationWindow m accept).step (some (simulated q p a b)) =
      some (if i.move = inward p then some (simulated i.target (!p) (if p then a else i.write)
        (if p then i.write else b)) else none) := by
  change TapeWindow.step simulationWindow m (simulated q p a b) = _
  rw [logical_step, selected]
  rfl

private theorem ref_overflow {m : Simulator} (accept : Bool → Bool) {q p a b : Bool} {i : BusyBeaver.Instruction Bool Bool}
    (word : Word) (selected : m.transition q (if p then b else a) = some i) (outward : i.move ≠ inward p) :
    reference m accept q p a b word = false := by
  have edge := ref_edge accept selected
  rw [ite_eq_right outward] at edge
  rw [reference, Machine.simulate, ite_eq_left (in_cap m accept _), edge]
  cases word.val with
  | zero => rfl
  | succ fuel => exact Machine.simulate_eq_false_of_overflow fuel (Nat.zero_lt_succ 0)

private theorem ref_exhausted {m : Simulator} (accept : Bool → Bool) {q p a b : Bool}
    {i : BusyBeaver.Instruction Bool Bool} {word : Word} (zero : word.val = 0)
    (selected : m.transition q (if p then b else a) = some i) : reference m accept q p a b word = false := by
  rw [reference, zero, Machine.simulate, ite_eq_left (in_cap m accept _), ref_edge accept selected]

private theorem ref_advance {m : Simulator} (accept : Bool → Bool) {q p a b : Bool}
    {i : BusyBeaver.Instruction Bool Bool} {word : Word} (positive : word.val ≠ 0)
    (selected : m.transition q (if p then b else a) = some i) (inWindow : i.move = inward p) :
    reference m accept q p a b word =
      reference m accept i.target (!p) (if p then a else i.write) (if p then i.write else b) (pred word) := by
  have edge := ref_edge accept selected
  rw [ite_eq_left inWindow] at edge
  have count : word.val = (pred word).val + 1 := by change word.val = word.val - 1 + 1; omega
  unfold reference
  conv_lhs => rw [count]
  rw [Machine.simulate, ite_eq_left (in_cap m accept _), edge]

private theorem append_steps {A : Type} {step : A → A → Prop} {i j : Nat} {a b c : A}
    (first : StepsN step i a b) (last : StepsN step j b c) : StepsN step (j + i) a c := by
  induction first with
  | nil => exact last
  | cons edge _ ih => exact .cons edge (ih last)

private theorem clipped_decision (m : Simulator) (accept : Bool → Bool) (q p a b : Bool) (word : Word) :
    ∃ n final, StepsN (Edge (machine m accept)) n (ready q p a b word) final ∧
      final.state = .halted (reference m accept q p a b word) := by
  have first := preflight m accept q p a b word
  cases selected : m.transition q (if p then b else a) with
  | none =>
    rw [selected] at first
    exact ⟨1, _, .cons first (.nil _), congrArg State.halted (ref_halt accept word selected).symm⟩
  | some i =>
    rw [selected] at first
    by_cases valid : i.move = inward p
    · simp only [ite_eq_left valid] at first
      obtain ⟨size, middle⟩ := native_block m accept p a b i.write i.target word
      by_cases zero : word.val = 0
      · rw [blockResult, ite_eq_left zero] at middle
        exact ⟨size + 1, _, .cons first middle, congrArg State.halted (ref_exhausted accept zero selected).symm⟩
      · rw [blockResult, ite_eq_right zero] at middle
        obtain ⟨length, final, tail, result⟩ := clipped_decision m accept i.target (!p)
          (if p then a else i.write) (if p then i.write else b) (pred word)
        rw [ref_advance accept zero selected valid]
        exact ⟨length + size + 1, final, .cons first (append_steps middle tail), result⟩
    · simp only [ite_eq_right valid] at first
      exact ⟨1, _, .cons first (.nil _), congrArg State.halted (ref_overflow accept word selected valid).symm⟩
termination_by word.val
decreasing_by simp [pred]; omega

private theorem lift {n : Nat} {m : BusyBeaver.Machine State Cell} {c d : Cfg}
    (path : StepsN (Edge m) n c d) {raw : BusyBeaver.Config State Cell}
    (repr : TapeWindow.Represents physicalWindow c raw) :
    ∃ final, StepsN (TapeWindow.WindowStep physicalWindow m) n raw final ∧
      TapeWindow.Represents physicalWindow d final := by
  induction path generalizing raw with
  | nil => exact ⟨raw, .nil _, repr⟩
  | cons edge _ ih =>
    have agrees := TapeWindow.step_agrees m (fun _ => false) repr
    have took : (TapeWindow.machine physicalWindow m (fun _ => false)).step (some _) = some (some _) := edge
    cases ran : m.step raw with
    | none => rw [ran, took] at agrees; contradiction
    | some next =>
      rw [ran] at agrees
      by_cases stays : physicalWindow.Contains next.head
      · simp only [ite_eq_left stays] at agrees
        obtain ⟨_, actual, nextRepr⟩ := agrees
        cases Option.some.inj (Option.some.inj (took.symm.trans actual))
        obtain ⟨final, tail, finalRepr⟩ := ih nextRepr
        exact ⟨final, .cons ⟨ran, stays⟩ tail, finalRepr⟩
      · simp only [ite_eq_right stays] at agrees
        exact (Option.some_ne_none _ (Option.some.inj (took.symm.trans agrees))).elim

theorem native_decision (m : Simulator) (accept : Bool → Bool) (q p a b : Bool) (word : Word)
    {raw : BusyBeaver.Config State Cell} (repr : TapeWindow.Represents physicalWindow (ready q p a b word) raw) :
    ∃ n final, StepsN (TapeWindow.WindowStep physicalWindow (machine m accept)) n raw final ∧
      final.state = .halted (reference m accept q p a b word) ∧ (machine m accept).step final = none := by
  obtain ⟨n, _, path, halts⟩ := clipped_decision m accept q p a b word
  obtain ⟨final, native, reprFinal⟩ := lift path repr
  have result := reprFinal.1.trans halts
  exact ⟨n, final, native, result, by simp [BusyBeaver.Machine.step, machine, result, kernel]⟩

private def leftSeed : List Cell := [(.lower, false)]

private def rightSeed : List Cell :=
  [(.bit true, false), (.bit true, false), (.bit true, false), (.bit true, false), (.upper, false)]

private theorem initial_represents :
    TapeWindow.Represents physicalWindow (ready false false false false (15 : Word)) initial := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro i
    have reads : (List.finRange 6).all (fun j => decide
        (initial.tape.nth (physicalWindow.position j - initial.head) =
          (ready false false false false (15 : Word)).cells[j.val])) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp reads i (List.mem_finRange i))
  · intro p outside
    have physical : ¬((0 : Int) ≤ p ∧ p ≤ 5) := outside
    have tape : initial.tape = Turing.Tape.mk₂ leftSeed rightSeed := by rfl
    change initial.tape.nth (p - 1) = default
    rw [tape]
    cases offset : p - 1 with
    | ofNat n =>
      change p - 1 = (n : Int) at offset
      have far : rightSeed.length ≤ n := by change 5 ≤ n; omega
      change (Turing.Tape.mk₂ leftSeed rightSeed).nth (n : Int) = default
      rw [Turing.Tape.mk₂, Turing.Tape.mk'_nth_nat, Turing.ListBlank.nth_mk]
      exact List.getI_eq_default _ far
    | negSucc n =>
      have far : leftSeed.length ≤ n := by change 1 ≤ n; omega
      change (Turing.ListBlank.mk leftSeed).nth n = default
      rw [Turing.ListBlank.nth_mk]
      exact List.getI_eq_default _ far

theorem decide_native (m : Simulator) (accept : Bool → Bool) :
    ∃ n final, StepsN (TapeWindow.WindowStep physicalWindow (machine m accept)) n initial final ∧
      final.state = .halted (TapeWindow.decide simulationWindow m accept) ∧ (machine m accept).step final = none := by
  obtain ⟨n, final, path, result, halted⟩ := native_decision m accept false false false false 15 initial_represents
  have agrees : reference m accept false false false false (15 : Word) = TapeWindow.decide simulationWindow m accept := by
    have count : TapeWindow.count simulationWindow Bool Bool = 16 := by decide
    unfold TapeWindow.decide Machine.decide
    rw [count]
    rfl
  exact ⟨n, final, path, result.trans (congrArg State.halted agrees), halted⟩

end Silmaril.Proofs.Computability.CappedSpace.NativeController
