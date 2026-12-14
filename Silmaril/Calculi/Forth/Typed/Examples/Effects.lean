module

public import Silmaril.Calculi.Forth.Typed.Examples.Thms
public import Silmaril.Calculi.Forth.Typed.Interpretation.Elgot

/-! # State, unhandled requests, faulting stores and recursive divergence -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Typed.Examples

open Effects Denotation

/-- Duplication spends one unit of credit. Zero credit gives no reply. -/
def meter : HandlerM Option Cell Unit Nat := fun p st =>
  if st.world = 0 then none else some (pureHandler machine p ⟨st.stack, st.world - 1⟩)

def typedMeter : Typed.Handler spec (StateT Nat Option) := fun p _ _ hp xs credit =>
  if credit = 0 then none else some (safeHandler primitive_safe p hp xs, credit - 1)

theorem meter_agrees : Open.Encodes meter typedMeter := by
  intro p i o hp x w
  simp only [meter, typedMeter, Open.lower, StateT.run, pureHandler, primitive_safe.models p i o hp x]
  split <;> rfl

def twice : Finite spec machine.dict (choose.erase ++ [.prim ()]) [.flag] [.num, .num, .num] :=
  choose.seq (.prim ⟨⟨[.num], [.num, .num]⟩, ⟨.num, rfl⟩, [.num], rfl, rfl⟩)

example : twice.cost + 1 = 8 := rfl

example : twice.execute machine.test meter ⟨[.inl true], 3⟩ =
    some (.ok ⟨[.inr 7, .inr 7, .inr 7], 1⟩) := rfl

example : (twice.denote machine.test typedMeter (argument false)).run 1 = none := rfl

theorem metered_execution (b : Bool) (credit : Nat) (r : Reply Cell Nat) :
    Exec (.ofMachine machine) (Support.optional.spec meter)
      (.start twice.erase [.inl b] credit) r ↔
      ∃ y : Stack spec [.num, .num, .num], ∃ v,
        (twice.denote machine.test typedMeter (argument b)).run credit = some (y, v) ∧
          r = .ok ⟨y.val, v⟩ :=
  twice.exec_iff_denote (rules := .ofMachine machine) Support.optional meter_agrees (argument b) credit r

/-- An unanswered request is blocked, even though all permitted replies are safe. -/
theorem no_credit : MayBlock (Support.optional.spec meter)
    (tree (.ofMachine machine) (.start [.prim ()] [.inr 7] 0)) := by
  apply mayBlock_iff.mpr
  refine ⟨0, _, .zero, stuck_iff.mpr ⟨(), _, rfl, ?_⟩⟩
  intro _ h; cases h

example : ¬ MayDiverge (Support.optional.spec meter)
    (tree (.ofMachine machine) (.start twice.erase [.inl true] 1)) :=
  twice.not_mayDiverge (rules := .ofMachine machine) ⟨[.inl true], 1⟩

/-- Faults can alter both the stack and the world. -/
def abort : Effects.Handler Cell Unit Nat :=
  fun _ st => .error .invalidOperand ⟨[], st.world + 1⟩

def abortPolicy : Open.Policy Cell Nat where
  live n := n = 0
  fault e st := e = .invalidOperand ∧ st = ⟨[], 1⟩

theorem abort_preserves : Open.Preserves spec abortPolicy (graph abort) := by
  rintro _ _ _ _ ⟨xs, n⟩ ⟨_, hn⟩ _ rfl
  change n = 0 at hn
  exact ⟨rfl, by subst n; rfl⟩

-- The first fault prevents the second primitive from spending another unit.
example : twice.execute machine.test abort ⟨[.inl false], 0⟩ =
    .error .invalidOperand ⟨[], 1⟩ := rfl

theorem loop_diverges : MayDiverge (graph (pureHandler machine))
    (tree (.ofMachine machine) (.start [.call .loop] [] ())) :=
  (mayDiverge_ofMachine machine _).mpr (fun n => loop_forever n [] [])

theorem loop_never_blocks : ¬ MayBlock (graph (pureHandler machine))
    (tree (.ofMachine machine) (.start [.call .loop] [] ())) :=
  Open.not_mayBlock (rules := .ofMachine machine) dict_typed (Open.ofMachine_preserves primitive_safe)
    (Open.graph_enabled _) (Open.start (s := ⟨[], ()⟩) loop ⟨.nil, trivial⟩)

end Silmaril.Calculi.Forth.Typed.Examples
