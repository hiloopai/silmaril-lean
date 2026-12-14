module

public import Silmaril.Calculi.Forth.Effects.Spec
public import Silmaril.Calculi.Forth.Effects.Models
public import Silmaril.Calculi.Forth.Thms
import Silmaril.Proofs.Calculi.Forth.Effects.Conservative

/-! # Operational adequacy of open, monadic and deterministic Forth -/

public section

namespace Silmaril.Calculi.Forth.Effects

universe v
variable {A N P W : Type} {rules : Rules A N P} {rel : PrimSpec A P W}
variable {c d : Config A N P W} {r : Result A N P W} {o : Reply A W} {i j n : Nat}

/-- Interpreting the request, if any, gives exactly the independent transition relation. -/
theorem step_dispatch_iff : Step rules rel c r ↔ (dispatch rules c).Allows rel r :=
  Proofs.stepDispatch

theorem stuck_iff :
    Stuck rules rel c ↔ ∃ p rest, dispatch rules c = .request p rest ∧
      ∀ o, ¬ rel p rest.store o :=
  Proofs.stuckIff

theorem Step.single (h : Step rules rel c r) : Runs rules rel 1 c r :=
  Proofs.single h

theorem Runs.append (h : Runs rules rel i c (.inr d)) (g : Runs rules rel j d r) :
    Runs rules rel (i + j) c r :=
  Proofs.append h g

theorem within_zero : Within rules rel 0 c r ↔ .inr c = r :=
  Proofs.withinZero

theorem within_succ : Within rules rel (n + 1) c r ↔
    (∃ o, Step rules rel c (.inl o) ∧ .inl o = r) ∨
    (∃ d, Step rules rel c (.inr d) ∧ Within rules rel n d r) :=
  Proofs.withinSucc

theorem Diverges.prefixes (h : Diverges rules rel c) (n : Nat) :
    ∃ d, Runs rules rel n c (.inr d) :=
  Proofs.prefixes h n

section Monadic

variable {m : Type → Type v} [Monad m] (O : Support m) (h : HandlerM m A P W)

theorem stepM_iff : Step rules (O.spec h) c r ↔ O.returns (stepM rules h c) r :=
  Proofs.stepIff O h

/-- Exact possible outcomes at this budget, including the residual configuration on suspension. -/
theorem runM_iff : Within rules (O.spec h) n c r ↔ O.returns (runM rules h n c) r :=
  Proofs.runIff O h

/-- Resumption needs only the monad laws. It neither repeats a primitive nor
executes any more instructions after a fault or normal termination. -/
theorem runM_add [LawfulMonad m] (i j : Nat) (c : Config A N P W) :
    runM rules h (i + j) c = (runM rules h i c >>= fun
      | .inl o => pure (.inl o)
      | .inr d => runM rules h j d) :=
  Proofs.runAdd h i j c

end Monadic

variable {f : Handler A P W}

theorem step_iff : Step rules (graph f) c r ↔ step rules f c = r :=
  Proofs.pureStep

theorem not_stuck : ¬ Stuck rules (graph f) c :=
  fun h => h ⟨_, step_iff.mpr rfl⟩

theorem run_iff : Within rules (graph f) n c r ↔ run rules f n c = r :=
  Proofs.pureRun

theorem run_more_iff : Runs rules (graph f) n c (.inr d) ↔ run rules f n c = .inr d :=
  run_iff (r := .inr d)

theorem run_terminal_iff :
    (∃ k, k ≤ n ∧ Runs rules (graph f) k c (.inl o)) ↔ run rules f n c = .inl o :=
  run_iff (r := .inl o)

theorem Runs.terminal_unique {t : Reply A W} (h : Runs rules (graph f) i c (.inl o))
    (g : Runs rules (graph f) j c (.inl t)) : i = j ∧ o = t :=
  Proofs.terminalUnique h g

theorem Exec.eventually (h : Exec rules (graph f) c o) :
    ∃ n, ∀ k ≥ n, run rules f k c = .inl o := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, fun _ hk => run_terminal_iff.mp ⟨n, hk, hn⟩⟩

/-- The converse from live prefixes to a single infinite path uses determinism. -/
theorem diverges_iff : Diverges rules (graph f) c ↔ ∀ n, ∃ d, run rules f n c = .inr d :=
  Proofs.diverges

section Original

variable (M : Machine A N P) (c : Config A N P W)

theorem step_ofMachine :
    let r := step (.ofMachine M) (pureHandler M) c
    r.move = M.step c.state ∧ r.world = c.world :=
  Proofs.liftStep M c

/-- Equal budgets, all continuations, and arbitrary inert worlds. -/
theorem run_ofMachine (n : Nat) :
    let r := run (.ofMachine M) (pureHandler M) n c
    r.observe = M.run n c.state ∧ r.world = c.world :=
  Proofs.liftRun M c n

theorem eval_ofMachine (o : Outcome A) :
    Eval M c.state o ↔ ∃ t, Exec (.ofMachine M) (graph (pureHandler M)) c t ∧ t.outcome = o :=
  Proofs.liftEval M c o

theorem diverges_ofMachine :
    Diverges (.ofMachine M) (graph (pureHandler M)) c ↔ ∀ n, M.run n c.state = none :=
  Proofs.liftDiverges M c

end Original
end Silmaril.Calculi.Forth.Effects
