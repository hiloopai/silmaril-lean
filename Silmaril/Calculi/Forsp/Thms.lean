module

public import Silmaril.Calculi.Forsp.Spec
public import Silmaril.Calculi.Forsp.Machine
public import Silmaril.Calculi.Forsp.Storage
public import Silmaril.Calculi.Forsp.Examples
public import Silmaril.Calculi.Forsp.Effects
public import Silmaril.Calculi.Forsp.Interaction
import Silmaril.Proofs.Calculi.Forsp.Examples
import Silmaril.Proofs.Calculi.Forsp.Interaction
import Silmaril.Proofs.Calculi.Forsp.Effects
import Silmaril.Proofs.Calculi.Forsp.Storage
import Silmaril.Proofs.Calculi.Forsp.Dispatch
import Silmaril.Proofs.Calculi.Forsp.Execution
import Silmaril.Proofs.Calculi.Forsp.Prefixes

/-! # Forsp execution and composition theorems -/

public section
namespace Silmaril.Calculi.Forsp

variable {S D P W : Type} [DecidableEq S] {rules : Rules S W} {rel : PrimSpec S D P W}
variable {c c' : ListConfig S D P W} {r : ListResult S D P W} {n m : Nat}

theorem Step.single (h : Step rules rel c r) : Runs rules rel 1 c r :=
  Proofs.single h

/-- Append an arbitrary continuation without changing the prefix cost. -/
theorem Runs.append (h : Runs rules rel n c (.more c')) (k : Runs rules rel m c' r) :
    Runs rules rel (n + m) c r :=
  Proofs.append h k

theorem Step.save (h : Step rules rel c r) (frames : List (Obj S D P × Env S D P)) :
    Step rules rel (c.save frames) (r.save frames) :=
  Proofs.stepSave h frames

/-- Execute under arbitrary saved frames. A final return restores the first
frame's environment and code, retaining the callee's stack and world. -/
theorem Runs.save (h : Runs rules rel n c r) (frames : List (Obj S D P × Env S D P)) :
    Runs rules rel n (c.save frames) (r.save frames) :=
  Proofs.runsSave h frames

theorem Runs.save_more (h : Runs rules rel n c (.more c'))
    (frames : List (Obj S D P × Env S D P)) :
    Runs rules rel n (c.save frames) (.more (c'.save frames)) :=
  h.save frames

theorem Runs.returnTo {st : ListStore S D P W} (h : Runs rules rel n c (.done st))
    (rest : Obj S D P) (env : Env S D P) (k : List (Obj S D P × Env S D P)) :
    Runs rules rel n (c.save ((rest, env) :: k))
      (.more ⟨.code rest, { st with env }, k⟩) :=
  h.save ((rest, env) :: k)

/-- Read a local transition or take exactly one permitted primitive reply. -/
theorem step_dispatch_iff : Step rules rel c r ↔
    match dispatch rules c with
    | .transition u => u = r
    | .request p rest => ∃ a, rel p c.store a ∧ resume rest c.kont a = r :=
  ⟨Proofs.allowed, Proofs.ofAllowed⟩

/-- The local transition is unique, even for a partial or branching relation. -/
theorem step_transition_iff {u : ListResult S D P W}
    (hd : dispatch rules c = .transition u) : Step rules rel c r ↔ u = r := by
  rw [step_dispatch_iff, hd]

/-- A request has precisely the outcomes obtained by resuming an allowed reply. -/
theorem step_request_iff {p : P} {rest : Obj S D P}
    (hd : dispatch rules c = .request p rest) :
    Step rules rel c r ↔ ∃ a, rel p c.store a ∧ resume rest c.kont a = r := by
  rw [step_dispatch_iff, hd]

theorem within_zero : Within rules rel 0 c r ↔ .more c = r :=
  Proofs.withinZero

theorem within_succ : Within rules rel (n + 1) c r ↔
    (Step rules rel c r ∧ r.terminal) ∨
    ∃ d, Step rules rel c (.more d) ∧ Within rules rel n d r :=
  Proofs.withinSucc

variable {f : ListHandler S D P W}

theorem step_iff : Step rules (graph f) c r ↔ step rules f c = r :=
  Proofs.stepIff

theorem Step.deterministic {r' : ListResult S D P W}
    (h : Step rules (graph f) c r) (h' : Step rules (graph f) c r') : r = r' :=
  (step_iff.mp h).symm.trans (step_iff.mp h')

/-- Partiality of a primitive is the only source of stuck configurations.
An unbound symbol or malformed computation instead takes an error step. -/
theorem stuck_iff : Stuck rules rel c ↔
    ∃ p rest, c.ctrl = .force (.prim p) rest ∧ ¬ ∃ a, rel p c.store a :=
  Proofs.stuckIff

theorem not_stuck : ¬ Stuck rules (graph f) c :=
  fun h => h ⟨_, step_iff.mpr rfl⟩

/-- Soundness and completeness at a fixed budget. -/
theorem run_iff : Within rules (graph f) n c r ↔ run rules f n c = r :=
  Proofs.runIff

theorem run_more_iff : Runs rules (graph f) n c (.more c') ↔ run rules f n c = .more c' :=
  Proofs.moreIff

theorem run_terminal_iff (hr : r.terminal) :
    (∃ i, i ≤ n ∧ Runs rules (graph f) i c r) ↔ run rules f n c = r :=
  Proofs.terminalIff hr

/-- A single exhausted budget is inconclusive. Exhaustion at *every* budget
characterizes an infinite execution for a total deterministic handler. -/
theorem diverges_iff : Diverges rules (graph f) c ↔ ∀ n, ∃ d, run rules f n c = .more d :=
  Proofs.divergesIff

theorem Runs.terminal_unique {u : ListResult S D P W}
    (h : Runs rules (graph f) n c r) (hr : r.terminal)
    (h' : Runs rules (graph f) m c u) (hu : u.terminal) : n = m ∧ r = u :=
  Proofs.terminalUnique h hr h' hu

theorem Diverges.no_terminal (h : Diverges rules (graph f) c) (hr : r.terminal) :
    ¬ Runs rules (graph f) n c r :=
  Proofs.noTerminal h hr

theorem Diverges.save (h : Diverges rules rel c) (frames : List (Obj S D P × Env S D P)) :
    Diverges rules rel (c.save frames) :=
  Proofs.divergesSave h frames

theorem Runs.diverges (h : Runs rules (graph f) n c (.more c'))
    (hd : Diverges rules (graph f) c') : Diverges rules (graph f) c :=
  Proofs.divergesAfter h hd

/-- A repeatable, nonempty prefix may grow the continuation on each cycle. -/
theorem Runs.diverges_of_loop {frames : List (Obj S D P × Env S D P)}
    (h : Runs rules (graph f) n c (.more (c.save frames))) (hn : 0 < n) :
    Diverges rules (graph f) c :=
  Proofs.divergesLoop hn h

/-- Resume a suspended run or retain a terminal result. No storage laws needed. -/
theorem run_add {E K : Type} [EnvOps S (Obj S D P) E] [StackOps (Obj S D P) K]
    (rules : Rules S W) (h : Handler S D P E K W) (i j : Nat) (c : Config S D P E K W) :
    run rules h (i + j) c = match run rules h i c with
      | .more c' => run rules h j c'
      | r => r :=
  Proofs.runAdd rules h i j c

/-! ## Running via primitive requests -/

section
variable {E K : Type} [EnvOps S (Obj S D P) E] [StackOps (Obj S D P) K]
variable {M : Type → Type} [Monad M] [LawfulMonad M]

theorem runM_id (rules : Rules S W) (f : Handler S D P E K W)
    (fuel : Nat) (cfg : Config S D P E K W) :
    Id.run (runM rules f fuel cfg) = run rules f fuel cfg :=
  Proofs.runId rules f fuel cfg

/-- Splitting fuel does not duplicate effects, including on failure. -/
theorem runM_add (rules : Rules S W) (h : HandlerM M S D P E K W)
    (i j : Nat) (cfg : Config S D P E K W) :
    runM rules h (i + j) cfg = (runM rules h i cfg >>= continueM rules h j) :=
  Proofs.runMAdd rules h i j cfg

/-- The two monadic execution strategies agree even without storage laws. -/
theorem runInteraction_eq_runM (rules : Rules S W) (h : HandlerM M S D P E K W)
    (fuel : Nat) (cfg : Config S D P E K W) :
    runInteraction rules h fuel cfg = runM rules h fuel cfg :=
  Proofs.interactionRun rules h fuel (.more cfg)

end

/-! ## Reference executions -/

theorem Examples.omega_diverges :
    Diverges Reference.rules (graph Reference.handler) (Reference.start Examples.omega) :=
  Proofs.omegaDiverges

/-- Kernel-checked execution of the user-defined conditional and fixed point. -/
theorem Examples.factorial_five :
    ∃ st, Runs Reference.rules (graph Reference.handler) 607
      (Reference.start (Examples.factorial 5)) (.done st) ∧
      st.stack = [] ∧ st.world.output = [.data 120] :=
  Proofs.factorialFive

/-! ## Storage refinement -/

instance {V : Type} : LawfulEnv S V (Array (S × V)) := Proofs.arrayEnv
instance {V : Type} : LawfulStack V (Array V) := Proofs.arrayStack

theorem runArray_eq_run (rules : Rules S W) (f : ListHandler S D P W)
    (n : Nat) (c : ListConfig S D P W) :
    runArray rules f n c = run rules f n c :=
  Proofs.arrayRun rules f n c

variable {E K : Type} [EnvOps S (Obj S D P) E] [StackOps (Obj S D P) K]
variable [LawfulEnv S (Obj S D P) E] [LawfulStack (Obj S D P) K] {h : Handler S D P E K W}

theorem Store.view_load (st : ListStore S D P W) : (st.load : Store E K W).view id = st :=
  Proofs.storeLoad st

theorem Config.view_load (c : ListConfig S D P W) :
    (c.load : Config S D P E K W).view id = c :=
  Proofs.configLoad c

theorem adapt_implements (f : ListHandler S D P W) :
    Implements (adapt f : Handler S D P E K W) f :=
  Proofs.adaptImplements f

/-- Change storage and project the world before interpreting any primitive. -/
theorem dispatch_view {X : Type} (world : W → X) (target : Rules S X)
    (hq : rules.quote = target.quote)
    (ha : ∀ w, target.alloc (world w) = ((rules.alloc w).1, world (rules.alloc w).2))
    (c : Config S D P E K W) :
    dispatch target (c.view world) =
      (dispatch rules c).map (B := .lists S D P X) (fun r => r.view world) id id :=
  Proofs.dispatchView world rules target hq ha c

omit [DecidableEq S] [LawfulEnv S (Obj S D P) E] [LawfulStack (Obj S D P) K] in
theorem resume_view {X : Type} (world : W → X) (rest : Obj S D P)
    (k : List (Obj S D P × E)) (reply : Action S D P × Store E K W) :
    (resume rest k reply).view world =
      resume rest (k.map (fun (body, e) => (body, EnvOps.view e)))
        (reply.1, reply.2.view world) :=
  Proofs.resumeView world rest k reply

theorem step_view (impl : Implements h f) (cfg : Config S D P E K W) :
    (step rules h cfg).view id = step rules f (cfg.view id) :=
  Proofs.stepView impl cfg

theorem run_view (impl : Implements h f) (fuel : Nat) (cfg : Config S D P E K W) :
    (run rules h fuel cfg).view id = run rules f fuel (cfg.view id) :=
  Proofs.runView impl fuel cfg

/-- Refinement and reflection of the list specification for every lawful
storage implementation, including at the exact suspension point. -/
theorem run_view_iff (impl : Implements h f) (cfg : Config S D P E K W) :
    Within rules (graph f) n (cfg.view id) r ↔ (run rules h n cfg).view id = r := by
  rw [run_view impl, run_iff]

/-! ## Monadic observations -/

instance {H : Type} : LawfulObservation (StateM H) H := Proofs.lawfulState
instance : LawfulObservation Option Unit := Proofs.lawfulOption
instance : LawfulObservation Id Unit := Proofs.lawfulId

variable {M : Type → Type} {H X : Type} [Monad M] [Observation M H] [LawfulObservation M H]
variable {handler : HandlerM M S D P E K W} {world : H → W → X}
variable {target : Rules S X} {spec : PrimSpec S D P X}

omit [Monad M] [LawfulObservation M H] in
theorem graphM_implements (rules : Rules S W)
    (handler : HandlerM M S D P (Env S D P) (Stack S D P) W) :
    ImplementsM rules handler (fun (s : H) w => (w, s)) (rules.withState H) (graphM handler) :=
  ⟨rfl, fun _ _ => rfl, fun _ _ _ _ => Iff.rfl⟩

theorem stepM_iff (impl : ImplementsM rules handler world target spec)
    (cfg : Config S D P E K W) (s : H) (out : ListResult S D P X) :
    Step target spec (cfg.view (world s)) out ↔
      ∃ u t, observes (stepM rules handler cfg) s u t ∧ u.view (world t) = out :=
  Proofs.stepMIff impl cfg s out

/-- The set of observable results is exactly the set of budgeted executions.
The intermediate external states must agree across successive primitive calls. -/
theorem runM_iff (impl : ImplementsM rules handler world target spec)
    (fuel : Nat) (cfg : Config S D P E K W) (s : H) (out : ListResult S D P X) :
    Within target spec fuel (cfg.view (world s)) out ↔
      ∃ u t, observes (runM rules handler fuel cfg) s u t ∧ u.view (world t) = out :=
  Proofs.runMIff impl fuel cfg s out

theorem runInteraction_iff [LawfulMonad M] (impl : ImplementsM rules handler world target spec)
    (fuel : Nat) (cfg : Config S D P E K W) (s : H) (out : ListResult S D P X) :
    Within target spec fuel (cfg.view (world s)) out ↔
      ∃ u t, observes (runInteraction rules handler fuel cfg) s u t ∧ u.view (world t) = out := by
  rw [runInteraction_eq_runM, runM_iff impl]

end Silmaril.Calculi.Forsp
