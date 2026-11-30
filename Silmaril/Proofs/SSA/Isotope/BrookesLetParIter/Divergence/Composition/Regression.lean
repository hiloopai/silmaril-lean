module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Composition.Thms

public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.Composition.Regression

open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes
open Silmaril.Semantics.Brookes.Divergence

abbrev Γ : Ctx Unit SCType := .nil
abbrev β : BoundCtx SCType 1 := .snoc .nil word
abbrev Control := Option Unit ⊕ Option (Nat ⊕ Nat)

private def inject (again : Bool) : Nat → Nat ⊕ Nat :=
  if again then Sum.inr else Sum.inl

def loadResult (again : Bool) : LetParIter.Tm Unit Instr 3 :=
  if again then .inr (Parallel.Tier.iterHasCase rfl) (.op (.load true) .unit)
  else .inl (Parallel.Tier.iterHasCase rfl) (.op (.load true) .unit)

private def loadDerivation (again : Bool) :
    Parallel.Derivation Instr Γ (.snoc (.snoc β word) unit) (loadResult again) (coprod word word) :=
  match again with
  | false => .inl (.op .unit)
  | true => .inr (.op .unit)

/-- Store the current feedback word using one thread and read it using the other. -/
def bodyDerivation (again : Bool) : Parallel.Derivation Instr Γ (.snoc β word)
    (.let₁ (.op (.store false) (.bv 0)) (loadResult again)) (coprod word word) :=
  .let₁ (.op .bv) (loadDerivation again)

def loopDerivation (again : Bool) : Parallel.Derivation Instr Γ β
    (.iter rfl (.bv 0) (.let₁ (.op (.store false) (.bv 0)) (loadResult again))) word :=
  .iter .bv (bodyDerivation again)

private def read (again : Bool) : Machine Store (Option (Nat ⊕ Nat)) (Nat ⊕ Nat) :=
  Machine.once ((instruction (.load true) ()).map (inject again))

private def body (again : Bool) (x : Nat) : Machine Store Control (Nat ⊕ Nat) :=
  (Machine.once (instruction (.store false) x)).bind (read again) (fun _ => none)

def loop (again : Bool) (input : Nat) : Machine Store (Unit ⊕ (Σ _ : Nat, Control)) Nat :=
  evalIterMachines (A := word) (B := word) (Machine.returning input) (body again)
    (fun _ => .inl none)

set_option backward.isDefEq.respectTransparency false in
private theorem body_completed (again : Bool) (input x : Nat) :
    (body again x).completed (.inl none) =
      LetParIter.denote (ε := Bool) pairing (bodyDerivation again) PUnit.unit ((PUnit.unit, input), x) := by
  rw [body, Machine.completed_bind, Machine.completed_once, instruction_completed]
  change (eval (.store false) x).bind (fun _ => (read again).completed none) =
    ((Behavior.ret x).bind (eval (.store false))).bind (fun a =>
      LetParIter.denote (ε := Bool) pairing (loadDerivation again) PUnit.unit (((PUnit.unit, input), x), a))
  rw [Behavior.ret_bind]
  congr 1
  funext a
  cases a
  rw [read, Machine.completed_once, Round.completed_map, instruction_completed,
    Behavior.mapResult_eq_bind]
  cases again <;>
    change _ = ((Behavior.ret ()).bind (eval (.load true))).bind _ <;>
    rw [Behavior.ret_bind] <;> rfl

theorem loop_agrees (again : Bool) (input : Nat) :
    (loop again input).completed (.inl ()) =
      LetParIter.denote (ε := Bool) pairing (loopDerivation again) PUnit.unit (PUnit.unit, input) := by
  apply completed_denote_iterMachines (.bv (i := 0)) (bodyDerivation again)
  · exact Machine.completed_returning input
  · exact body_completed again input

private abbrev LoopControl := Unit ⊕ (Σ _ : Nat, Control)

private def writing (x : Nat) : LoopControl := .inr ⟨x, .inl none⟩
private def wrote (x : Nat) : LoopControl := .inr ⟨x, .inl (some ())⟩
private def reading (x : Nat) : LoopControl := .inr ⟨x, .inr none⟩
private def readValue (again : Bool) (x : Nat) : LoopControl := .inr ⟨x, .inr (some (inject again x))⟩

private theorem start_step (again : Bool) (x : Nat) :
    (loop again x).Steps (.inl ()) .silent (writing x) :=
  ⟨rfl, rfl⟩

private theorem write_step (again : Bool) (input old x : Nat) :
    (loop again input).Steps (writing x) (.visible (state old none, state x none)) (wrote x) :=
  ⟨⟨x, .inl (some ())⟩, ⟨.inl (some ()), ⟨some (), ⟨(), rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩

private theorem next_step (again : Bool) (input x : Nat) :
    (loop again input).Steps (wrote x) .silent (reading x) :=
  ⟨⟨x, .inr none⟩, ⟨.inr none, ⟨rfl, rfl⟩, rfl⟩, rfl⟩

private theorem read_step (again : Bool) (input x : Nat) :
    (loop again input).Steps (reading x) (.visible (state x none, state x none)) (readValue again x) :=
  ⟨⟨x, .inr (some (inject again x))⟩,
    ⟨.inr (some (inject again x)), ⟨some (inject again x), ⟨inject again x, ⟨x, rfl, rfl⟩, rfl⟩, rfl⟩,
      rfl⟩, rfl⟩

private theorem feedback_step (input x : Nat) :
    (loop true input).Steps (readValue true x) .silent (writing x) :=
  ⟨⟨x, .inl none⟩, ⟨rfl, rfl⟩, rfl⟩

/-- The initial write changes the shared cell. The subsequent load returns that word. -/
theorem loop_returns (old x : Nat) :
    ((loop false x).completed (.inl ())).completes (state old none) (state x none) x := by
  let s := state old none
  let t := state x none
  apply Behavior.completes_generate_iff.mpr
  refine ⟨[(s, s), (s, t), (t, t), (t, t), (t, t)], by simp, ?_,
    .cons (.cons (.cons (.cons (.cons (.nil _)))))⟩
  exact .step (start_step false x) rfl
    (.step (write_step false x old x) rfl
      (.step (next_step false x x) rfl
        (.step (read_step false x x) rfl (.done rfl t))))

private def cycleControl (x k : Nat) : LoopControl :=
  match k % 4 with
  | 0 => writing x
  | 1 => wrote x
  | 2 => reading x
  | _ => readValue true x

private def cycleLabel (x k : Nat) : Label Store :=
  if k % 2 = 0 then .visible (state x none, state x none) else .silent

private theorem cycle_step (x k : Nat) :
    (loop true x).Steps (cycleControl x k) (cycleLabel x k) (cycleControl x (k + 1)) := by
  have h : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases h with h | h | h | h
  · have h' : (k + 1) % 4 = 1 := by omega
    have parity : k % 2 = 0 := by omega
    simpa [cycleControl, cycleLabel, h, h', parity] using write_step true x x x
  · have h' : (k + 1) % 4 = 2 := by omega
    have parity : k % 2 = 1 := by omega
    simpa [cycleControl, cycleLabel, h, h', parity] using next_step true x x
  · have h' : (k + 1) % 4 = 3 := by omega
    have parity : k % 2 = 0 := by omega
    simpa [cycleControl, cycleLabel, h, h', parity] using read_step true x x
  · have h' : (k + 1) % 4 = 0 := by omega
    have parity : k % 2 = 1 := by omega
    simpa [cycleControl, cycleLabel, h, h', parity] using feedback_step x x

private def productiveRun (x : Nat) : (loop true x).InfiniteRun (.inl ()) (state x none) where
  control
    | 0 => .inl ()
    | k + 1 => cycleControl x k
  store _ := state x none
  label
    | 0 => .silent
    | k + 1 => cycleLabel x k
  starts := rfl
  initialStore := rfl
  steps
    | 0 => start_step true x
    | k + 1 => cycle_step x k
  realizes
    | 0 => rfl
    | k + 1 => by
      change (cycleLabel x k).Realizes _ _
      unfold cycleLabel
      split <;> rfl

/-- The productive observation includes both atomic accesses of the first body call,
even though these accesses leave the chosen store unchanged. -/
theorem loop_productive (x : Nat) :
    ∃ prefixes, (loop true x).Productive (.inl ()) (state x none) prefixes ∧
      prefixes [(state x none, state x none), (state x none, state x none)] := by
  let run := productiveRun x
  refine ⟨fun trace => ∃ n, run.prefix n = trace, ⟨run, ?_, fun _ => Iff.rfl⟩, 4, rfl⟩
  intro n
  refine ⟨2 * n + 1, by omega, (state x none, state x none), ?_⟩
  have parity : (2 * n) % 2 = 0 := by omega
  change cycleLabel x (2 * n) = _
  simp [cycleLabel, parity]

def dispatchLoop (x : Nat) : Machine Store (Unit ⊕ (Σ _ : Nat, Unit)) Nat :=
  evalIterMachines (A := word) (B := word) (Machine.returning x)
    (fun a => Machine.returning (.inr a)) (fun _ => ())

/-- Infinitely many feedback dispatches suffice for divergence even when
each individual body invocation returns immediately. -/
theorem dispatch_silent (x : Nat) : (dispatchLoop x).SilentDivergence (.inl ()) (state x none) [] := by
  let run : (dispatchLoop x).InfiniteRun (.inl ()) (state x none) :=
    { control := fun k => match k with | 0 => .inl () | _ + 1 => .inr ⟨x, ()⟩
      store := fun _ => state x none
      label := fun _ => .silent
      starts := rfl
      initialStore := rfl
      steps := fun k => match k with
        | 0 => ⟨rfl, rfl⟩
        | _ + 1 => ⟨⟨x, ()⟩, ⟨rfl, rfl⟩, rfl⟩
      realizes := fun _ => rfl }
  exact ⟨run, 0, rfl, fun _ _ => rfl⟩

end Silmaril.Isotope.BrookesLetParIter.Divergence.Composition.Regression
