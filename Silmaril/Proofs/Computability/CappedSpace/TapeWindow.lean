module

public import Silmaril.Computability.CappedSpace.TapeWindow.Defs
public import Silmaril.Computability.CappedSpace.Thms
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

public section

namespace Silmaril.Proofs.Computability.CappedSpace.TapeWindow

open Silmaril.Computability
open Silmaril.Computability.CappedSpace (Machine)
open Silmaril.Computability.CappedSpace.TapeWindow
open Silmaril.Semantics.Operational (StepsN)

variable {Q Γ : Type} [Inhabited Γ] {w : Window}

private theorem contains_position (i : Fin w.width) : w.Contains (w.position i) := by
  have hi := i.isLt
  unfold Window.width at hi
  unfold Window.Contains Window.position
  omega

private theorem index?_of_contains {p : Int} (inside : w.Contains p) :
    ∃ i, w.index? p = some i ∧ w.position i = p := by
  unfold Window.index?
  rw [dite_eq_left inside]
  refine ⟨_, rfl, ?_⟩
  unfold Window.position Window.Contains at *
  dsimp
  omega

private theorem index?_of_outside {p : Int} (outside : ¬ w.Contains p) : w.index? p = none := by
  simp [Window.index?, outside]

private theorem move_preserves_absolute (tape : Turing.Tape Γ) (dir : Turing.Dir) (head p : Int) :
    (tape.move dir).nth (p - moveHead dir head) = tape.nth (p - head) := by
  cases dir
  · rw [moveHead, Turing.Tape.move_left_nth, show p - (head - 1) - 1 = p - head by omega]
  · rw [moveHead, Turing.Tape.move_right_nth, show p - (head + 1) + 1 = p - head by omega]

theorem initial_represents [Inhabited Q] :
    Represents w (initial w : Config w Q Γ) BusyBeaver.Machine.initial := by
  have blank (i : Int) : (default : Turing.Tape Γ).nth i = default := by
    cases i with
    | ofNat i => cases i <;> rfl
    | negSucc i => rfl
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp [BusyBeaver.Machine.initial, initial, Window.position, Window.origin]
  · intro i
    simpa [initial, BusyBeaver.Machine.initial] using blank (w.position i)
  · intro p _
    simpa [BusyBeaver.Machine.initial] using blank p

private theorem update_represents {c : Config w Q Γ} {native : BusyBeaver.Config Q Γ}
    (repr : Represents w c native) (instruction : BusyBeaver.Instruction Q Γ) {i : Fin w.width}
    (head : w.position i = moveHead instruction.move native.head) :
    Represents w ⟨instruction.target, i, c.cells.set c.head.val instruction.write c.head.isLt⟩
      ⟨instruction.target, moveHead instruction.move native.head,
        (native.tape.write instruction.write).move instruction.move⟩ := by
  obtain ⟨_, atHead, cells, blank⟩ := repr
  refine ⟨rfl, head.symm, ?_, ?_⟩
  · intro j
    change ((native.tape.write instruction.write).move instruction.move).nth
        (w.position j - moveHead instruction.move native.head) = _
    rw [move_preserves_absolute, Turing.Tape.write_nth, Vector.getElem_set]
    have same : w.position j - native.head = 0 ↔ c.head.val = j.val := by
      rw [atHead]
      unfold Window.position
      omega
    simp only [same, cells j]
  · intro p outside
    have different : p - native.head ≠ 0 := by
      intro same
      have eq : p = w.position c.head := by omega
      exact outside (eq ▸ contains_position c.head)
    change ((native.tape.write instruction.write).move instruction.move).nth
        (p - moveHead instruction.move native.head) = default
    rw [move_preserves_absolute, Turing.Tape.write_nth, ite_eq_right different, blank p outside]

theorem step_agrees (m : BusyBeaver.Machine Q Γ) (accept : Q → Bool)
    {c : Config w Q Γ} {native : BusyBeaver.Config Q Γ} (repr : Represents w c native) :
    match m.step native with
    | none => (machine w m accept).step (some c) = none
    | some next =>
      if w.Contains next.head then
        ∃ target, (machine w m accept).step (some c) = some (some target) ∧ Represents w target next
      else (machine w m accept).step (some c) = some none := by
  have fields := repr
  obtain ⟨state, head, cells, _⟩ := fields
  have reads : native.tape.head = c.cells[c.head.val] := by
    have read := cells c.head
    rwa [← head, sub_self, Turing.Tape.nth_zero] at read
  cases action : m.transition c.state c.cells[c.head.val] with
  | none => simp [BusyBeaver.Machine.step, state, reads, action, machine, step]
  | some instruction =>
    let next : BusyBeaver.Config Q Γ := ⟨instruction.target, moveHead instruction.move native.head,
      (native.tape.write instruction.write).move instruction.move⟩
    have nativeStep : m.step native = some next := by
      simp only [BusyBeaver.Machine.step, state, reads, action, Option.map_some]
      rfl
    rw [nativeStep]
    by_cases inside : w.Contains (moveHead instruction.move native.head)
    · obtain ⟨i, found, located⟩ := index?_of_contains inside
      simp only [next, ite_eq_left inside]
      refine ⟨_, ?_, update_represents repr instruction located⟩
      simp [machine, step, action, ← head, found]
    · have outside := index?_of_outside inside
      simp [next, inside, machine, step, action, ← head, outside]

omit [Inhabited Γ] in
private theorem configCode (w : Window) [Fintype Q] [Fintype Γ] :
    ∃ encode : Config w Q Γ → Fin (count w Q Γ), Function.Injective encode := by
  let project (c : Config w Q Γ) : Q × Fin w.width × (Fin w.width → Γ) :=
    (c.state, c.head, c.cells.get)
  have injective : Function.Injective project := by
    intro ⟨xs, xh, xc⟩ ⟨ys, yh, yc⟩ same
    simp only [project, Prod.mk.injEq] at same
    obtain ⟨rfl, rfl, same⟩ := same
    have cells : xc = yc := Vector.ext (fun i hi => congrFun same ⟨i, hi⟩)
    cases cells
    rfl
  have card : Fintype.card (Q × Fin w.width × (Fin w.width → Γ)) = count w Q Γ := by
    simp [count, Fintype.card_prod, Nat.mul_assoc]
  let encode := Fintype.equivFinOfCardEq card
  exact ⟨encode ∘ project, encode.injective.comp injective⟩

omit [Inhabited Γ] in
theorem capBound (w : Window) (m : BusyBeaver.Machine Q Γ) (accept : Q → Bool)
    [Fintype Q] [Fintype Γ] : (machine w m accept).CapBound 0 (count w Q Γ) := by
  obtain ⟨encode, injective⟩ := configCode (Q := Q) (Γ := Γ) w
  let config (c : {c // (machine w m accept).space c ≤ 0}) : Config w Q Γ :=
    match c with
    | ⟨none, h⟩ => (Nat.not_succ_le_zero 0 h).elim
    | ⟨some c, _⟩ => c
  refine ⟨encode ∘ config, injective.comp ?_⟩
  intro ⟨x, hx⟩ ⟨y, hy⟩ same
  cases x with
  | none => exact (Nat.not_succ_le_zero 0 hx).elim
  | some x =>
    cases y with
    | none => exact (Nat.not_succ_le_zero 0 hy).elim
    | some y => exact Subtype.ext (congrArg some same)

private theorem snapshot {c : BusyBeaver.Config Q Γ} (eligible : Eligible w c) :
    ∃ config, Represents w config c := by
  obtain ⟨i, _, atHead⟩ := index?_of_contains eligible.1
  refine ⟨⟨c.state, i, Vector.ofFn (fun j => c.tape.nth (w.position j - c.head))⟩,
    rfl, atHead.symm, ?_, eligible.2⟩
  intro j
  simp

private theorem tape_ext {x y : Turing.Tape Γ} (cells : ∀ i, x.nth i = y.nth i) : x = y := by
  obtain ⟨xh, xl, xr⟩ := x
  obtain ⟨yh, yl, yr⟩ := y
  have head : xh = yh := cells 0
  have left : xl = yl := Turing.ListBlank.ext (fun i => cells (.negSucc i))
  have right : xr = yr := Turing.ListBlank.ext (fun i => cells (.ofNat (i + 1)))
  cases head
  cases left
  cases right
  rfl

private theorem native_unique {c : Config w Q Γ} {x y : BusyBeaver.Config Q Γ}
    (left : Represents w c x) (right : Represents w c y) : x = y := by
  have state := left.1.trans right.1.symm
  have head := left.2.1.trans right.2.1.symm
  have tape : x.tape = y.tape := by
    apply tape_ext
    intro offset
    let p := x.head + offset
    have lx : p - x.head = offset := by dsimp [p]; omega
    have ly : p - y.head = offset := by rw [← head, lx]
    suffices h : x.tape.nth (p - x.head) = y.tape.nth (p - y.head) by simpa only [lx, ly] using h
    by_cases inside : w.Contains p
    · obtain ⟨i, _, located⟩ := index?_of_contains inside
      rw [← located, left.2.2.1 i, right.2.2.1 i]
    · rw [left.2.2.2 p inside, right.2.2.2 p inside]
  cases x
  cases y
  cases state
  cases head
  cases tape
  rfl

theorem nativeCode (w : Window) [Fintype Q] [Fintype Γ] :
    ∃ encode : {c : BusyBeaver.Config Q Γ // Eligible w c} → Fin (count w Q Γ), Function.Injective encode := by
  obtain ⟨encode, injective⟩ := configCode (Q := Q) (Γ := Γ) w
  let config (c : {c : BusyBeaver.Config Q Γ // Eligible w c}) : Config w Q Γ :=
    (snapshot c.property).choose
  refine ⟨encode ∘ config, injective.comp ?_⟩
  intro x y same
  have left : Represents w (config x) x.val := (snapshot x.property).choose_spec
  have right : Represents w (config y) y.val := (snapshot y.property).choose_spec
  exact Subtype.ext (native_unique left (same.symm ▸ right))

private theorem from_window_path {m : BusyBeaver.Machine Q Γ} (accept : Q → Bool)
    {n : Nat} {native final : BusyBeaver.Config Q Γ} (path : StepsN (WindowStep w m) n native final)
    {c : Config w Q Γ} (repr : Represents w c native) :
    ∃ last, StepsN ((machine w m accept).CappedStep 0) n (some c) (some last) ∧ Represents w last final := by
  induction path generalizing c with
  | nil => exact ⟨c, .nil _, repr⟩
  | cons edge _ ih =>
    have agrees := step_agrees m accept repr
    rw [edge.1] at agrees
    simp only [ite_eq_left edge.2] at agrees
    obtain ⟨target, taken, reprTarget⟩ := agrees
    obtain ⟨last, path, reprLast⟩ := ih reprTarget
    exact ⟨last, .cons ⟨taken, Nat.le_refl _⟩ path, reprLast⟩

theorem eligible_of_path {m : BusyBeaver.Machine Q Γ} [Inhabited Q] {n : Nat}
    {final : BusyBeaver.Config Q Γ} (path : StepsN (WindowStep w m) n BusyBeaver.Machine.initial final) :
    Eligible w final := by
  obtain ⟨c, _, repr⟩ := from_window_path (fun _ => false) path initial_represents
  exact ⟨repr.2.1.symm ▸ contains_position c.head, repr.2.2.2⟩

omit [Inhabited Γ] in
private theorem eligible_source {m : BusyBeaver.Machine Q Γ} {accept : Q → Bool}
    {n : Nat} {first last : Option (Config w Q Γ)}
    (path : StepsN ((machine w m accept).CappedStep 0) n first last)
    (lastEligible : (machine w m accept).space last ≤ 0) : first ≠ none := by
  intro outside
  cases path with
  | nil =>
    rw [outside] at lastEligible
    exact Nat.not_succ_le_zero 0 lastEligible
  | cons edge _ =>
    have sourceEligible := edge.2
    rw [outside] at sourceEligible
    exact Nat.not_succ_le_zero 0 sourceEligible

private theorem to_window_path {m : BusyBeaver.Machine Q Γ} {accept : Q → Bool}
    {n : Nat} {first last : Option (Config w Q Γ)}
    (path : StepsN ((machine w m accept).CappedStep 0) n first last)
    (lastEligible : (machine w m accept).space last ≤ 0)
    {c : Config w Q Γ} {native : BusyBeaver.Config Q Γ} (start : first = some c)
    (repr : Represents w c native) :
    ∃ final lastConfig, StepsN (WindowStep w m) n native final ∧ last = some lastConfig ∧
      Represents w lastConfig final := by
  induction path generalizing c native with
  | nil => exact ⟨native, c, .nil _, start, repr⟩
  | cons edge tail ih =>
    have agrees := step_agrees m accept repr
    have taken := edge.1
    rw [Machine.Step, start] at taken
    cases nativeStep : m.step native with
    | none =>
      rw [nativeStep] at agrees
      exact (Option.some_ne_none _ (taken.symm.trans agrees)).elim
    | some target =>
      rw [nativeStep] at agrees
      by_cases inside : w.Contains target.head
      · simp only [ite_eq_left inside] at agrees
        obtain ⟨nextConfig, boundedStep, reprNext⟩ := agrees
        obtain ⟨final, lastConfig, trace, lastEq, reprLast⟩ :=
          ih lastEligible (Option.some.inj (taken.symm.trans boundedStep)) reprNext
        exact ⟨final, lastConfig, .cons ⟨nativeStep, inside⟩ trace, lastEq, reprLast⟩
      · simp only [ite_eq_right inside] at agrees
        exact (eligible_source tail lastEligible (Option.some.inj (taken.symm.trans agrees))).elim

private theorem halt_iff {m : BusyBeaver.Machine Q Γ} {accept : Q → Bool}
    {c : Config w Q Γ} {native : BusyBeaver.Config Q Γ} (repr : Represents w c native) :
    (machine w m accept).step (some c) = none ↔ m.step native = none := by
  have agrees := step_agrees m accept repr
  cases nativeStep : m.step native <;> rw [nativeStep] at agrees
  case none => exact ⟨fun _ => rfl, fun _ => agrees⟩
  case some next =>
    by_cases inside : w.Contains next.head
    · simp only [ite_eq_left inside] at agrees
      obtain ⟨_, step, _⟩ := agrees
      simp [step]
    · simp only [ite_eq_right inside] at agrees
      simp [agrees]

theorem decide_eq_true_iff (w : Window) (m : BusyBeaver.Machine Q Γ) (accept : Q → Bool)
    [Inhabited Q] [Fintype Q] [Fintype Γ] :
    decide w m accept = true ↔
      ∃ n final, StepsN (WindowStep w m) n BusyBeaver.Machine.initial final ∧
        m.step final = none ∧ accept final.state = true := by
  rw [CappedSpace.TapeWindow.decide, Machine.decide_eq_true_iff (capBound w m accept)]
  constructor
  · rintro ⟨n, last, ⟨path, lastEligible⟩, halted, accepted⟩
    obtain ⟨final, c, trace, rfl, repr⟩ := to_window_path path lastEligible rfl initial_represents
    exact ⟨n, final, trace, (halt_iff repr).mp halted, repr.1.symm ▸ accepted⟩
  · rintro ⟨n, final, trace, halted, accepted⟩
    obtain ⟨c, path, repr⟩ := from_window_path accept trace initial_represents
    exact ⟨n, some c, ⟨path, Nat.le_refl _⟩, (halt_iff repr).mpr halted, by
      change accept c.state = true
      rwa [repr.1] at accepted⟩

omit [Inhabited Γ] in
private theorem simulate_false_of_path {m : BusyBeaver.Machine Q Γ} {accept : Q → Bool}
    {n : Nat} {source target : Option (Config w Q Γ)}
    (path : StepsN ((machine w m accept).CappedStep 0) n source target)
    (fails : ∀ fuel, (machine w m accept).simulate 0 target fuel = false) (fuel : Nat) :
    (machine w m accept).simulate 0 source fuel = false := by
  induction path generalizing fuel with
  | nil => exact fails fuel
  | cons edge _ ih =>
    have taken := edge.1
    change (machine w m accept).step _ = some _ at taken
    cases fuel with
    | zero => rw [Machine.simulate, ite_eq_left edge.2, taken]
    | succ fuel =>
      rw [Machine.simulate, ite_eq_left edge.2, taken]
      exact ih fails fuel

theorem decide_eq_false_of_overflow {m : BusyBeaver.Machine Q Γ} (accept : Q → Bool)
    [Inhabited Q] [Fintype Q] [Fintype Γ] {n : Nat} {last next : BusyBeaver.Config Q Γ}
    (path : StepsN (WindowStep w m) n BusyBeaver.Machine.initial last)
    (attempt : m.step last = some next) (outside : ¬ w.Contains next.head) : decide w m accept = false := by
  obtain ⟨c, boundedPath, repr⟩ := from_window_path accept path initial_represents
  have agrees := step_agrees m accept repr
  rw [attempt] at agrees
  have overflow : (machine w m accept).step (some c) = some none := by
    simpa only [ite_eq_right outside] using agrees
  unfold CappedSpace.TapeWindow.decide Machine.decide
  refine simulate_false_of_path boundedPath (fun fuel => ?_) _
  have room : (machine w m accept).space (some c) ≤ 0 := Nat.le_refl _
  cases fuel with
  | zero => rw [Machine.simulate, ite_eq_left room, overflow]
  | succ fuel =>
    rw [Machine.simulate, ite_eq_left room, overflow]
    exact Machine.simulate_eq_false_of_overflow fuel (Nat.zero_lt_succ 0)

end Silmaril.Proofs.Computability.CappedSpace.TapeWindow
