module

public import Silmaril.Computability.CappedSpace.CountdownHandoff.Defs
public import Silmaril.Computability.CappedSpace.BinaryCountdown.Thms
public import Silmaril.Computability.CappedSpace.TapeWindow.Thms

public section

namespace Silmaril.Proofs.Computability.CappedSpace.CountdownHandoff

open Silmaril.Computability
open Silmaril.Computability.CappedSpace
open Silmaril.Computability.CappedSpace.CountdownHandoff
open Silmaril.Semantics.Operational (StepsN)

variable {Q Γ : Type} [Inhabited Γ]

private theorem padded_length {A : Type} [Inhabited A] (xs : List A) (n : Nat) :
    (xs ++ List.replicate (n - xs.length) default).length = max xs.length n := by
  simp only [List.length_append, List.length_replicate]
  omega

private theorem blank_pad {A : Type} [Inhabited A] (xs : List A) (n : Nat) :
    Turing.ListBlank.mk (xs ++ List.replicate n default) = Turing.ListBlank.mk xs :=
  Quotient.sound' (Or.inr ⟨n, rfl⟩)

private theorem pack_counter (xs : List BinaryCountdown.Symbol) (ys : List Γ) :
    Turing.ListBlank.mk ((pack xs ys).map Prod.fst) = Turing.ListBlank.mk xs := by
  rw [pack, List.map_fst_zip, blank_pad]
  rw [padded_length, padded_length, Nat.max_comm]

private theorem pack_simulator (xs : List BinaryCountdown.Symbol) (ys : List Γ) :
    Turing.ListBlank.mk ((pack xs ys).map Prod.snd) = Turing.ListBlank.mk ys := by
  rw [pack, List.map_snd_zip, blank_pad]
  rw [padded_length, padded_length, Nat.max_comm]

theorem pack_length (xs : List BinaryCountdown.Symbol) (ys : List Γ) :
    (pack xs ys).length = max xs.length ys.length := by
  rw [pack, List.length_zip, padded_length, padded_length, Nat.max_comm ys.length xs.length, min_self]

theorem prepare_views (q : Q) (anchor : Int) (left right : List Γ) (bits : List Bool) :
    counterView .borrow (prepare q left right bits) = BinaryCountdown.input bits ∧
    simulatorView q anchor (prepare q left right bits) = simulatorSource q anchor left right := by
  constructor
  · simp only [prepare, counterView, BinaryCountdown.input, BinaryCountdown.cursor,
      counterTrack, Turing.Tape.mk₂, Turing.Tape.map_mk', Turing.ListBlank.map_mk,
      pack_counter]
    rfl
  · simp [prepare, simulatorView, simulatorSource, simulatorTrack, Turing.Tape.mk₂,
      Turing.Tape.map_mk', pack_simulator]

theorem work_width (left right digits : Nat) :
    (workWindow left right digits).width = max 1 left + max (digits + 1) right := by
  simp only [workWindow, TapeWindow.Window.width]
  omega

private def execute {A S : Type} [Inhabited A] (c : BusyBeaver.Config S A)
    (i : BusyBeaver.Instruction S A) : BusyBeaver.Config S A :=
  ⟨i.target, TapeWindow.moveHead i.move c.head, (c.tape.write i.write).move i.move⟩

private theorem selected_step {A S : Type} [Inhabited A] (m : BusyBeaver.Machine S A)
    {c : BusyBeaver.Config S A} {i : BusyBeaver.Instruction S A}
    (selected : m.transition c.state c.tape.head = some i) : m.step c = some (execute c i) := by
  simp only [BusyBeaver.Machine.step, selected, Option.map_some]
  rfl

private theorem absolute_move {A : Type} [Inhabited A] (t : Turing.Tape A) (d : Turing.Dir) (p h : Int) :
    (t.move d).nth (p - TapeWindow.moveHead d h) = t.nth (p - h) := by
  cases d
  · rw [TapeWindow.moveHead, Turing.Tape.move_left_nth, show p - (h - 1) - 1 = p - h by omega]
  · rw [TapeWindow.moveHead, Turing.Tape.move_right_nth, show p - (h + 1) + 1 = p - h by omega]

private theorem frame {A B S : Type} [Inhabited A] (f : A → B)
    {c : BusyBeaver.Config S A} {i : BusyBeaver.Instruction S A}
    (same : f i.write = f c.tape.head) (p : Int) :
    f ((execute c i).tape.nth (p - (execute c i).head)) = f (c.tape.nth (p - c.head)) := by
  change f (((c.tape.write i.write).move i.move).nth (p - TapeWindow.moveHead i.move c.head)) = _
  rw [absolute_move, Turing.Tape.write_nth]
  split <;> simp_all

private theorem map_nth {A B : Type} [Inhabited A] [Inhabited B] (f : Turing.PointedMap A B)
    (t : Turing.Tape A) (p : Int) : (t.map f).nth p = f (t.nth p) := by
  cases p with
  | ofNat n => cases n <;> simp [Turing.Tape.nth, Turing.Tape.map]
  | negSucc n => simp [Turing.Tape.nth, Turing.Tape.map]

private theorem tape_ext {A : Type} [Inhabited A] {x y : Turing.Tape A}
    (same : ∀ p, x.nth p = y.nth p) : x = y := by
  cases x with | mk xh xl xr =>
    cases y with | mk yh yl yr =>
      have head : xh = yh := same 0
      have left : xl = yl := Turing.ListBlank.ext (fun n => same (.negSucc n))
      have right : xr = yr := Turing.ListBlank.ext (fun n => same (.ofNat (n + 1)))
      cases head; cases left; cases right; rfl

omit [Inhabited Γ] in
private theorem counter_action {window : TapeWindow.Window} {anchor : Int} {m : BusyBeaver.Machine Q Γ}
    {q : Q} {phase : BinaryCountdown.State} {a : Γ} {b : BinaryCountdown.Symbol}
    {i : BusyBeaver.Instruction BinaryCountdown.State BinaryCountdown.Symbol}
    (selected : BinaryCountdown.machine.transition phase b = some i) :
    (machine window anchor m).transition (.countdown phase q) (b, a) =
      some ⟨(i.write, a), i.move, .countdown i.target q⟩ := by
  cases phase with
  | borrow => simp [machine, selected]
  | rewind ok => simp [machine, selected]
  | done ok => simp [BinaryCountdown.machine] at selected

private theorem counter_edge {window : TapeWindow.Window} {anchor : Int} {m : BusyBeaver.Machine Q Γ}
    {q : Q} {c d : BusyBeaver.Config BinaryCountdown.State BinaryCountdown.Symbol} {current : Config Q Γ}
    (edge : BinaryCountdown.machine.step c = some d) (mode : current.state = .countdown c.state q)
    (repr : counterView c.state current = c) :
    ∃ next, (machine window anchor m).step current = some next ∧ next.state = .countdown d.state q ∧
      counterView d.state next = d ∧ ∀ p, (cellAt next p).2 = (cellAt current p).2 := by
  cases selected : BinaryCountdown.machine.transition c.state c.tape.head with
  | none => simp [BusyBeaver.Machine.step, selected] at edge
  | some i =>
    have eq := Option.some.inj (edge.symm.trans (selected_step BinaryCountdown.machine selected))
    subst d
    have head : current.head = c.head := congrArg BusyBeaver.Config.head repr
    have tape : current.tape.map counterTrack = c.tape := congrArg BusyBeaver.Config.tape repr
    have read : current.tape.head.1 = c.tape.head := by
      simpa [counterTrack] using congrArg Turing.Tape.head tape
    let lifted : BusyBeaver.Instruction (State Q) (Cell Γ) :=
      ⟨(i.write, current.tape.head.2), i.move, .countdown i.target q⟩
    have action : (machine window anchor m).transition current.state current.tape.head = some lifted := by
      rw [mode]
      exact counter_action (show BinaryCountdown.machine.transition c.state current.tape.head.1 = some i by
        rw [read, selected])
    refine ⟨execute current lifted, selected_step _ action, rfl, ?_, frame Prod.snd rfl⟩
    simp only [counterView, execute, lifted, head, Turing.Tape.map_move, Turing.Tape.map_write, tape]
    rfl

private theorem lift_counter {window : TapeWindow.Window} {anchor : Int} {m : BusyBeaver.Machine Q Γ}
    {left right digits n : Nat} {q : Q} {c d : BusyBeaver.Config BinaryCountdown.State BinaryCountdown.Symbol}
    {current : Config Q Γ} (path : StepsN (TapeWindow.WindowStep (BinaryCountdown.workWindow digits)
      BinaryCountdown.machine) n c d)
    (mode : current.state = .countdown c.state q) (repr : counterView c.state current = c) :
    ∃ last, StepsN (TapeWindow.WindowStep (workWindow left right digits) (machine window anchor m)) n current last ∧
      last.state = .countdown d.state q ∧ counterView d.state last = d ∧
      ∀ p, (cellAt last p).2 = (cellAt current p).2 := by
  induction path generalizing current with
  | nil => exact ⟨current, .nil _, mode, repr, fun _ => rfl⟩
  | cons edge _ ih =>
    obtain ⟨next, taken, nextMode, nextRepr, preserved⟩ := counter_edge (m := m) (window := window)
      (anchor := anchor) edge.1 mode repr
    have inside := edge.2
    rw [← congrArg BusyBeaver.Config.head nextRepr] at inside
    change (BinaryCountdown.workWindow digits).Contains next.head at inside
    have inCombined : (workWindow left right digits).Contains next.head := by
      unfold BinaryCountdown.workWindow TapeWindow.Window.Contains at inside
      unfold workWindow TapeWindow.Window.Contains
      dsimp at inside ⊢
      omega
    obtain ⟨last, tail, lastMode, lastRepr, lastFrame⟩ := ih nextMode nextRepr
    exact ⟨last, .cons ⟨taken, inCombined⟩ tail, lastMode, lastRepr, fun p => (lastFrame p).trans (preserved p)⟩

private theorem simulator_edge {window : TapeWindow.Window} {anchor : Int} {m : BusyBeaver.Machine Q Γ}
    {left right digits : Nat} (positiveWidth : 0 < digits) {q : Q} {current : Config Q Γ}
    {target : BusyBeaver.Config Q Γ} (mode : current.state = .countdown (.done true) q)
    (head : current.head = 1) (edge : TapeWindow.WindowStep window m (simulatorView q anchor current) target) :
    ∃ final, TapeWindow.WindowStep (workWindow left right digits) (machine window anchor m) current final ∧
      final.state = .returned target.state ∧ simulatorView target.state anchor final = target ∧
      (∀ p, (cellAt final p).1 = (cellAt current p).1) ∧ (machine window anchor m).step final = none := by
  cases selected : m.transition q current.tape.head.2 with
  | none =>
    have taken := edge.1
    simp [BusyBeaver.Machine.step, simulatorView, simulatorTrack, selected] at taken
  | some i =>
    have taken := edge.1
    have native := selected_step m (c := simulatorView q anchor current) selected
    have eq := Option.some.inj (taken.symm.trans native)
    subst target
    have guard : window.Contains (TapeWindow.moveHead i.move anchor) := by
      simpa [execute, simulatorView, head] using edge.2
    let lifted : BusyBeaver.Instruction (State Q) (Cell Γ) :=
      ⟨(current.tape.head.1, i.write), i.move, .returned i.target⟩
    have action : (machine window anchor m).transition current.state current.tape.head = some lifted := by
      rw [mode]
      have sym : (current.tape.head.1, current.tape.head.2) = current.tape.head := Prod.eta _
      conv_lhs => rw [← sym]
      simp [machine, lifted, selected, guard]
    have inside : (workWindow left right digits).Contains (execute current lifted).head := by
      cases direction : i.move <;>
        simp [execute, lifted, head, direction, TapeWindow.moveHead, workWindow, TapeWindow.Window.Contains]
      omega
    refine ⟨execute current lifted, ⟨selected_step _ action, inside⟩, rfl, ?_, frame Prod.fst rfl, ?_⟩
    · cases direction : i.move
      · simp [execute, simulatorView, lifted, head, direction, TapeWindow.moveHead, Turing.Tape.map_move,
          simulatorTrack]; omega
      · simp [execute, simulatorView, lifted, head, direction, TapeWindow.moveHead, Turing.Tape.map_move,
          simulatorTrack]
    · simp [BusyBeaver.Machine.step, execute, lifted, machine]

theorem run_counter (window : TapeWindow.Window) (anchor : Int) (m : BusyBeaver.Machine Q Γ)
    (q : Q) (left right : List Γ) (bits : List Bool) :
    ∃ n middle, CounterRun window anchor m q left right bits n middle := by
  obtain ⟨n, path, _⟩ := BinaryCountdown.run_subtractOne bits
  obtain ⟨middle, prefixPath, mode, repr, simFrame⟩ := lift_counter (m := m) (window := window) (anchor := anchor)
    (left := left.length) (right := right.length) path (current := prepare q left right bits) rfl
    (prepare_views q anchor left right bits).1
  have head : middle.head = 1 := congrArg BusyBeaver.Config.head repr
  have view : simulatorView q anchor middle = simulatorSource q anchor left right := by
    rw [← (prepare_views q anchor left right bits).2]
    have eq : middle.tape.map simulatorTrack = (prepare q left right bits).tape.map simulatorTrack := by
      apply tape_ext
      intro p
      have same := simFrame (p + 1)
      simp only [cellAt, head, prepare, Int.add_sub_cancel, map_nth, simulatorTrack] at same ⊢
      exact same
    simp [simulatorView, head, prepare, eq]
  refine ⟨n, middle, prefixPath, mode, repr, view, simFrame, fun exhausted => ?_⟩
  simp [BusyBeaver.Machine.step, machine, mode, exhausted, BinaryCountdown.output, BinaryCountdown.cursor]

theorem run_round (window : TapeWindow.Window) (anchor : Int) (m : BusyBeaver.Machine Q Γ)
    (q : Q) (left right : List Γ) (bits : List Bool) {target : BusyBeaver.Config Q Γ}
    (positive : 0 < BinaryCountdown.value bits)
    (edge : TapeWindow.WindowStep window m (simulatorSource q anchor left right) target) :
    Round window anchor m q left right bits target := by
  have ok := ((BinaryCountdown.subtractOne_spec bits).1).mpr positive
  obtain ⟨n, middle, counterRun⟩ := run_counter window anchor m q left right bits
  have ⟨_, mode, repr, view, _, _⟩ := counterRun
  rw [ok] at mode
  have head : middle.head = 1 := congrArg BusyBeaver.Config.head repr
  have width : 0 < bits.length := by
    cases bits with
    | nil => exact (Nat.lt_irrefl 0 positive).elim
    | cons => simp
  obtain ⟨final, took, finalMode, finalView, counterFrame, halted⟩ :=
    simulator_edge (left := left.length) (right := right.length) width mode head (view.symm ▸ edge)
  exact ⟨n, middle, final, counterRun, ok, took, finalMode, finalView, counterFrame, halted⟩

theorem run_window_round {w : TapeWindow.Window} {m : BusyBeaver.Machine Q Γ}
    {q : Q} {anchor : Int} {left right : List Γ} {bits : List Bool} {c next : TapeWindow.Config w Q Γ}
    (repr : TapeWindow.Represents w c (simulatorSource q anchor left right))
    (positive : 0 < BinaryCountdown.value bits) (advance : TapeWindow.step w m c = some (some next)) :
    ∃ target, Round w anchor m q left right bits target ∧ TapeWindow.Represents w next target := by
  have agrees := TapeWindow.step_agrees m (fun _ => false) repr
  have taken : (TapeWindow.machine w m (fun _ => false)).step (some c) = some (some next) := advance
  cases native : m.step (simulatorSource q anchor left right) with
  | none =>
    rw [native] at agrees
    rw [taken] at agrees
    contradiction
  | some target =>
    rw [native] at agrees
    by_cases inside : w.Contains target.head
    · simp only [ite_eq_left inside] at agrees
      obtain ⟨simulated, step, represented⟩ := agrees
      cases Option.some.inj (Option.some.inj (taken.symm.trans step))
      exact ⟨target, run_round w anchor m q left right bits positive ⟨native, inside⟩, represented⟩
    · simp only [ite_eq_right inside] at agrees
      rw [taken] at agrees
      exact (Option.some_ne_none _ (Option.some.inj agrees)).elim

end Silmaril.Proofs.Computability.CappedSpace.CountdownHandoff
