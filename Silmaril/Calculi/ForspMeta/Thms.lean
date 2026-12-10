module

public import Silmaril.Calculi.ForspMeta.Choice
public import Silmaril.Calculi.ForspMeta.Walk
public import Silmaril.Calculi.Forsp.Thms
import Silmaril.Proofs.Calculi.ForspMeta.Choice
import Silmaril.Proofs.Calculi.ForspMeta.Enumerate
import Silmaril.Proofs.Calculi.ForspMeta.Dispatch
import Silmaril.Proofs.Calculi.ForspMeta.Execution
import Silmaril.Proofs.Calculi.ForspMeta.Relation

/-! # Soundness and completeness of Forsp in Forsp -/

public section
namespace Silmaril.Calculi.ForspMeta
open Forsp

variable {S D P W : Type} [DecidableEq S] (g : Rules S W) (h : ListHandler S D P W)
variable (rel : PrimSpec S D P W) (choices : Replies S D P W)
variable (n : Nat) (c : ListConfig S D P W) (r : ListResult S D P W)

/-- Even a guest force or compute request is passive data on the host stack. -/
theorem handler_data_only (p : Op) (st : State S D P W) :
    (handler g h p st).1 = .next ∨ ∃ e, (handler g h p st).1 = .fail e :=
  Proofs.dataOnly g h p st

/-- After two input instructions all variation is on the stack. -/
theorem load_interpreter :
    Runs rules (graph (handler g h)) 2 (start n c)
      (.more (.start interpreter bindings [.data (.num n), .data (.result (.more c))] ())) :=
  run_more_iff.mpr rfl

theorem budget_eq : budget n = 13 + (n + 1) * 134 := rfl

/-- The dispatch block exposes exactly one local result or one guest request
and its reply continuation. The slot `n` and the callee `self` are opaque
to `tick`. This also applies to loops without a guest budget. -/
theorem walk_tick (self : Val S D P W) :
    walk g Program.tick [.data (.result (.more c)), .data (.num n), self] =
      match dispatch g c with
      | .transition r => expect n self r
      | .request p rest => .ask p c.store fun a => expect n self (resume rest c.kont a) :=
  Proofs.dispatches c n self

/-! ## Arbitrary primitive relations -/

theorem liftPrim_graph : liftPrim g (graph h) = graph (handler g h) :=
  Proofs.liftGraph g h

theorem liftPrim_data_only {op : Op} {st : State S D P W} {a}
    (ha : liftPrim g rel op st a) : a.1 = .next ∨ ∃ e, a.1 = .fail e :=
  Proofs.liftDataOnly g rel ha

/-- Equality of whole outcome sets, including the empty set. There are
no additional undecodable host outcomes at any sufficient budget. -/
theorem host_within_iff (out : ListResult Name (Cell S D P W) Op Unit)
    {m : Nat} (hm : budget n ≤ m) :
    Within rules (liftPrim g rel) m (start n c) out ↔
      ∃ r, Within g rel n c r ∧ returned r = out :=
  Proofs.hostIff g rel n c out hm

/-- Independent choices at successive invocations, even with identical
requests. Neither totality nor determinism is assumed. -/
theorem realizes_rel :
    Realizes (Within g rel) rules (liftPrim g rel) start (fun st => decode (.done st)) budget :=
  Proofs.realizesRel g rel

/-- For finite reply lists, membership in the executed interpreter's
output list is exactly reachability in the guest semantics. -/
theorem mem_interpretAll :
    r ∈ interpretAll g choices n c ↔ Within g (offered choices) n c r :=
  Proofs.memInterpretAll g choices n c r

/-- Exactly two outcomes when enabled, none when blocked. The successful
branch suspends at guest budget 2 and finishes with any larger budget. -/
theorem Choice.outcomes (enabled : Bool) (extra : Nat) {m : Nat} (hm : budget (extra + 2) ≤ m)
    (out : ListResult Name (Cell String Nat Unit Nat) Op Unit) :
    Within rules (liftPrim Choice.lang (Choice.spec enabled)) m
      (start (extra + 2) Choice.program) out ↔
      enabled = true ∧ (returned (Choice.success extra) = out ∨ returned Choice.refused = out) := by
  rw [host_within_iff Choice.lang (Choice.spec enabled) _ _ _ hm]
  simp only [Proofs.choice, and_assoc, exists_and_left, or_and_right, exists_or, exists_eq_left']

/-! ## Total deterministic handlers -/

/-- The host always returns normally with exactly one encoded guest result. -/
theorem simulation :
    ∃ i st, i ≤ budget n ∧ Runs rules (graph (handler g h)) i (start n c) (.done st) ∧
      st.stack = [.data (.result (run g h n c))] :=
  Proofs.simulation g h n c

/-- Bidirectional correctness in terms of independent derivations on both sides. -/
theorem realizes : Realizes (Within g (graph h)) rules (graph (handler g h))
    start (fun st => decode (.done st)) budget :=
  Proofs.realizes g h

theorem observation {m : Nat} (hm : budget n ≤ m) :
    decode (run rules (handler g h) m (start n c)) = some (run g h n c) :=
  Proofs.observation g h n c hm

theorem interpret_eq : interpret g h n c = some (run g h n c) :=
  observation g h n c (Nat.le_refl _)

theorem within_iff :
    Within g (graph h) n c r ↔ interpret g h n c = some r := by
  rw [interpret_eq, Option.some.injEq, run_iff]

theorem step_iff :
    Step g (graph h) c r ↔ interpret g h 1 c = some r := by
  rw [interpret_eq, Option.some.injEq, Forsp.step_iff, run]
  cases step g h c <;> rfl

/-- Live results cover exactly the requested number of transitions. -/
theorem suspended_iff (d : ListConfig S D P W) :
    Runs g (graph h) n c (.more d) ↔ interpret g h n c = some (.more d) := by
  rw [interpret_eq, Option.some.injEq, run_more_iff]

/-- Every finite success or fault is reported and every report has a derivation. -/
theorem finite_iff (hr : r.terminal) :
    (∃ i, Runs g (graph h) i c r) ↔ ∃ n, interpret g h n c = some r :=
  Proofs.finiteIff g h hr

theorem diverges_iff :
    Diverges g (graph h) c ↔ ∀ i, ∃ d, interpret g h i c = some (.more d) := by
  simp only [Forsp.diverges_iff, interpret_eq, Option.some.injEq]

/-- Run the interpreter itself as quoted guest data in a second instance. -/
theorem interpret_twice :
    (interpret rules (handler g h) (budget n) (start n c)).bind decode =
      some (run g h n c) := by
  rw [interpret_eq, Option.bind_some, observation g h n c (Nat.le_refl _)]

/-- Transfer the core's kernel-checked fixed-point example to the internal machine. -/
theorem factorial_five :
    ∃ st, interpret Reference.rules Reference.handler 607
      (Reference.start (Examples.factorial 5)) = some (.done st) ∧
      st.stack = [] ∧ st.world.output = [.data 120] := by
  obtain ⟨st, hr, hs⟩ := Examples.factorial_five
  exact ⟨st, (within_iff ..).mp ⟨607, Nat.le_refl _, hr, .inl rfl⟩, hs⟩

variable {X Y S' D' P' W' : Type} [DecidableEq S']
variable {guest : Nat → X → Y → Prop} {a : Rules S W} {p : PrimSpec S D P W}
variable {b : Rules S' W'} {q : PrimSpec S' D' P' W'}
variable {load : Nat → X → ListConfig S D P W} {obs : ListStore S D P W → Option Y}
variable {load' : Nat → ListConfig S D P W → ListConfig S' D' P' W'}
variable {obs' : ListStore S' D' P' W' → Option (ListResult S D P W)} {f k : Nat → Nat}

/-- Put one correct interpreter inside another. The fuels compose in the
opposite order to the readouts. Neither primitive relation need be functional. -/
theorem Realizes.comp (inner : Realizes guest a p load obs f)
    (outer : Realizes (Within a p) b q load' obs' k) :
    Realizes guest b q (fun n x => load' (f n) (load n x))
      (fun st => (obs' st).bind (onDone obs)) (k ∘ f) :=
  Proofs.compose inner outer

end Silmaril.Calculi.ForspMeta
