module

public import Silmaril.Machine.BNIL.Ninja.Check
public import Silmaril.Proofs.Machine.BNIL.Ninja.Scalar

public section

namespace Silmaril.Proofs.Machine.BNIL.Ninja
open Silmaril.Machine.BNIL Silmaril.Machine.BNIL.Ninja Simulation

variable {src : Lift} {c : Cursor} {v w : Vars} {pos : Position} {s : State}

/-- At each source block boundary the target has the same predecessor and
    label. Only scratch slots can differ. A tail transfer starts afresh. -/
inductive Related : Position → State → SourceStep → Prop where
  | done {word s} : Related (.done word) s (.done word s)
  | active {c : Cursor} {w : Vars} {s}
      (safe : c.fn.safe = true) (vs : c.vars.size = c.fn.names.size)
      (ws : w.size = c.fn.names.size) (agree : Agree c.fn.scratch c.vars w) :
      Related (.active c) s (.next ⟨c.fn.emit, c.pc, c.prev, 0, w⟩ [] s)

private theorem bind_size (fn : Routine) (args : List UInt64) :
    (bindArgs fn args).size = fn.names.size := by
  suffices ∀ (xs : List (Nat × UInt64)) (a : Vars),
      (xs.foldl (fun acc (i, x) => acc.set! i (some x)) a).size = a.size from
    (this _ _).trans (Array.size_replicate ..)
  intro xs
  induction xs with
  | nil => intro a; rfl
  | cons x xs ih =>
    intro a
    rw [List.foldl_cons, ih, Array.size_set!]

theorem start_sound {id : Nat} {args : List UInt64}
    (safe : src.safe = true) (ok : start src id args = some c) (s : State) :
    ∃ f, entry src.emit id args = .ok f ∧ Related (.active c) s (.next f [] s) := by
  unfold start at ok
  cases get : src.functions[id]? with
  | none => rw [get] at ok; contradiction
  | some fn =>
    rw [get] at ok
    simp only [bind, Option.bind] at ok
    cases first : fn.blocks[0]? with
    | none => rw [first] at ok; contradiction
    | some b =>
      rw [first] at ok
      by_cases len : fn.params.length = args.length
      · simp [len, guard] at ok
        subst c
        have good := Array.all_eq_true_iff_forall_mem.mp safe fn (Array.mem_of_getElem? get)
        refine ⟨⟨fn.emit, b.label, none, 0, bindArgs fn args⟩, ?_,
          .active good (bind_size ..) (bind_size ..) (fun _ _ => rfl)⟩
        simp only [entry, Lift.emit, Array.getElem?_map, get, Option.map_some, Routine.emit,
          first, len, beq_self_eq_true, ↓reduceIte]
        rfl
      · simp [len, guard] at ok

private theorem pure_eq {fn : Routine} {e : Scalar}
    (safe : e.pureSafe fn.scratch fn.names.size = true) (agree : Agree fn.scratch v w) :
    e.pureEval v = eval w e.expr := by
  simp only [Scalar.pureSafe, Bool.and_eq_true, List.isEmpty_iff] at safe
  exact Scalar.pure_sound safe.1 agree safe.2

private theorem args_eq {fn : Routine} {args : List Scalar}
    (safe : args.all (Scalar.pureSafe fn.scratch fn.names.size) = true)
    (agree : Agree fn.scratch v w) :
    args.mapM (Scalar.pureEval v) = (args.map Scalar.expr).mapM (eval w) := by
  induction args with
  | nil => rfl
  | cons e es ih =>
    simp only [List.all_cons, Bool.and_eq_true] at safe
    rw [List.map_cons, List.mapM_cons, List.mapM_cons, pure_eq safe.1 agree, ih safe.2]

theorem depart_sound {e : Exit} {fn : Routine} {pc : Nat}
    (safe : src.safe = true) (good : fn.safe = true)
    (check : e.safe fn.scratch fn.names.size = true)
    (vs : v.size = fn.names.size) (ws : w.size = fn.names.size)
    (agree : Agree fn.scratch v w)
    (exit : depart src fn pc v e = some pos) (s : State) (prev : Option Nat) (i : Nat) :
    ∃ step, stepTerm src.emit ⟨fn.emit, pc, prev, i, w⟩ [] s e.emit = .ok step ∧
      Related pos s step := by
  cases e with
  | jump dst =>
    cases exit
    exact ⟨_, rfl, .active good vs ws agree⟩
  | branch cond yes no =>
    rw [depart, pure_eq check agree] at exit
    cases h : eval w cond.expr with
    | error => rw [h] at exit; contradiction
    | ok x =>
      rw [h] at exit
      cases exit
      simp only [Exit.emit, stepTerm, h]
      exact ⟨_, rfl, .active good vs ws agree⟩
  | ret value =>
    rw [depart, pure_eq check agree] at exit
    cases h : eval w value.expr with
    | error => rw [h] at exit; contradiction
    | ok x =>
      rw [h] at exit
      cases exit
      simp only [Exit.emit, stepTerm, h]
      exact ⟨_, rfl, .done⟩
  | retPop rax =>
    simp only [Exit.safe, Bool.and_eq_true, Bool.not_eq_true'] at check
    rw [depart, agree rax check.1] at exit
    cases h : w[rax]? with
    | none => rw [h] at exit; contradiction
    | some val =>
      rw [h] at exit
      cases val with
      | none => contradiction
      | some x =>
        cases exit
        simp only [Exit.emit, stepTerm, eval, h]
        exact ⟨_, rfl, .done⟩
  | tail id args =>
    rw [depart, args_eq check agree] at exit
    cases h : (args.map Scalar.expr).mapM (eval w) with
    | error => rw [h] at exit; contradiction
    | ok words =>
      rw [h] at exit
      change (start src id words).bind (fun c => some (Position.active c)) = some pos at exit
      obtain ⟨c, started, eq⟩ := Option.bind_eq_some_iff.mp exit
      cases eq
      obtain ⟨f, ent, rel⟩ := start_sound safe started s
      simp only [Exit.emit, stepTerm, h, bind, Except.bind, ent]
      exact ⟨_, rfl, rel⟩

end Silmaril.Proofs.Machine.BNIL.Ninja
