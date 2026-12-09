module

public import Silmaril.Machine.BNIL.Ninja.Body
public import Silmaril.Proofs.Machine.BNIL.Ninja.Scalar
public import Silmaril.Proofs.Machine.BNIL.Ninja.Phi

import Silmaril.Proofs.Machine.BNIL.Bytes

public section

namespace Silmaril.Machine.BNIL.Ninja
open Silmaril.Proofs.Machine.BNIL.Ninja

variable {l : MemoryLayout} {tag : UInt64} {v w v' : Vars} {s s' : State}
  {scratch : Nat → Bool} {locals : Nat} {msg : String}
  {i : Instruction} {body : List Instruction}

private theorem mask64 (x : UInt64) : mask 64 x = x :=
  UInt64.and_neg_one

private theorem step_ok (safe : i.safe scratch locals = true) (sz : w.size = locals)
    (vs : v.size = locals) (agree : Agree scratch v w)
    (ok : i.step l tag v s = .ok (v', s')) :
    v'.size = locals ∧ ∃ w', acts l tag w s i.emit = .ok (w', s') ∧
      w'.size = locals ∧ Agree scratch v' w' := by
  cases i with
  | set dst e =>
    simp only [Instruction.safe, Bool.and_eq_true] at safe
    rw [Instruction.step] at ok
    cases ev : e.eval v l tag s with
    | error => rw [ev] at ok; contradiction
    | ok p =>
      obtain ⟨x, after⟩ := p
      rw [ev] at ok
      cases ok
      obtain ⟨u, loads, us, rel, value⟩ := Scalar.sound safe.1.1 sz agree ev
      refine ⟨(Array.size_set! ..).trans vs, u.set! dst (some x), ?_,
        (Array.size_set! ..).trans us, rel.set (vs.trans us.symm) dst _⟩
      simp only [Instruction.emit, acts_append, loads, bind, Except.bind, acts, act, value]
      rfl
  | setReg dst bytes e =>
    simp only [Instruction.safe, Bool.and_eq_true] at safe
    rw [Instruction.step] at ok
    cases ev : e.eval v l tag s with
    | error => rw [ev] at ok; contradiction
    | ok p =>
      obtain ⟨x, after⟩ := p
      rw [ev] at ok
      cases ok
      obtain ⟨u, loads, us, rel, value⟩ := Scalar.sound safe.1.1.1 sz agree ev
      refine ⟨(Array.size_set! ..).trans vs, u.set! dst (some (mask (8 * bytes) x)), ?_,
        (Array.size_set! ..).trans us, rel.set (vs.trans us.symm) dst _⟩
      simp only [Instruction.emit, acts_append, loads, bind, Except.bind, acts, act, eval,
        value, pure, Except.pure, mask64]
      rfl
  | store bytes addr e =>
    simp only [Instruction.safe, Bool.and_eq_true, List.isEmpty_iff] at safe
    rw [Instruction.step] at ok
    cases ha : addr.pureEval v with
    | error => rw [ha] at ok; contradiction
    | ok a =>
      simp only [ha, bind, Except.bind] at ok
      cases ev : e.eval v l tag s with
      | error => rw [ev] at ok; contradiction
      | ok p =>
        obtain ⟨x, after⟩ := p
        rw [ev] at ok
        cases access : checkAccess l a bytes with
        | error => rw [access] at ok; contradiction
        | ok accessOk =>
          cases accessOk
          rw [access] at ok
          cases ok
          obtain ⟨u, loads, us, rel, value⟩ := Scalar.sound safe.1.1 sz agree ev
          rw [Scalar.pure_sound safe.1.2 rel safe.2] at ha
          refine ⟨vs, u, ?_, us, rel⟩
          simp only [Instruction.emit, acts_append, loads, bind, Except.bind, acts, act,
            ha, access, value]
          rfl

private theorem step_trap (safe : i.safe scratch locals = true) (sz : w.size = locals)
    (agree : Agree scratch v w) (ready : i.ready v)
    (err : i.step l tag v s = .error msg) :
    acts l tag w s i.emit = .error msg := by
  cases i with
  | set dst e =>
    simp only [Instruction.safe, Bool.and_eq_true] at safe
    rw [Instruction.step] at err
    cases ev : e.eval v l tag s with
    | ok p => cases p; rw [ev] at err; contradiction
    | error =>
      rw [ev] at err
      cases err
      rw [Instruction.emit, acts_append, Scalar.trap safe.1.1 sz agree ready.1 ev]
      rfl
  | setReg dst bytes e =>
    simp only [Instruction.safe, Bool.and_eq_true] at safe
    rw [Instruction.step] at err
    cases ev : e.eval v l tag s with
    | ok p => cases p; rw [ev] at err; contradiction
    | error =>
      rw [ev] at err
      cases err
      rw [Instruction.emit, acts_append, Scalar.trap safe.1.1.1 sz agree ready.1 ev]
      rfl
  | store bytes addr e =>
    simp only [Instruction.safe, Bool.and_eq_true, List.isEmpty_iff] at safe
    obtain ⟨a, ha⟩ := ready.2
    simp only [Instruction.step, ha, bind, Except.bind] at err
    rw [Instruction.emit, acts_append]
    cases ev : e.eval v l tag s with
    | error =>
      rw [ev] at err
      cases err
      rw [Scalar.trap safe.1.1 sz agree ready.1 ev]
      rfl
    | ok p =>
      obtain ⟨x, after⟩ := p
      rw [ev] at err
      cases access : checkAccess l a bytes with
      | ok accessOk => cases accessOk; rw [access] at err; contradiction
      | error =>
        rw [access] at err
        cases err
        obtain ⟨u, loads, _, rel, _⟩ := Scalar.sound safe.1.1 sz agree ev
        rw [Scalar.pure_sound safe.1.2 rel safe.2] at ha
        simp only [loads, bind, Except.bind, acts, act, ha, access]

theorem body_ok (safe : bodySafe scratch locals body = true) (sz : w.size = locals)
    (vs : v.size = locals) (agree : Agree scratch v w)
    (ok : Body l tag v s body (.ok (v', s'))) :
    v'.size = locals ∧ ∃ w', acts l tag w s (emitBody body) = .ok (w', s') ∧
      w'.size = locals ∧ Agree scratch v' w' := by
  induction body generalizing v w s with
  | nil => cases ok; exact ⟨vs, w, rfl, sz, agree⟩
  | cons i rest ih =>
    simp only [bodySafe, List.all_cons, Bool.and_eq_true] at safe
    cases ok with
    | next step more =>
      obtain ⟨vs', u, head, us, rel⟩ := step_ok safe.1 sz vs agree step
      obtain ⟨vs'', w', tail, ws, rel'⟩ := ih safe.2 us vs' rel more
      refine ⟨vs'', w', ?_, ws, rel'⟩
      rw [emitBody, List.flatMap_cons, acts_append, head]
      exact tail

theorem body_trap (safe : bodySafe scratch locals body = true) (sz : w.size = locals)
    (vs : v.size = locals) (agree : Agree scratch v w)
    (err : Body l tag v s body (.error msg)) :
    acts l tag w s (emitBody body) = .error msg := by
  induction body generalizing v w s with
  | nil => cases err
  | cons i rest ih =>
    simp only [bodySafe, List.all_cons, Bool.and_eq_true] at safe
    rw [emitBody, List.flatMap_cons, acts_append]
    cases err with
    | next step more =>
      obtain ⟨vs', u, head, us, rel⟩ := step_ok safe.1 sz vs agree step
      rw [head]
      exact ih safe.2 us vs' rel more
    | fault ready step =>
      rw [step_trap safe.1 sz agree ready step]
      rfl

/-- Neither an access error nor a missing byte can masquerade as target
    exhaustion. This fact uses only the source evaluator and byte primitives. -/
private def NotExhausted {α : Type} (r : Except String α) : Prop :=
  r ≠ .error "instruction budget exhausted"

private theorem NotExhausted.bind {α β : Type} {r : Except String α} {k : α → Except String β}
    (hr : NotExhausted r) (hk : ∀ x, NotExhausted (k x)) : NotExhausted (r >>= k) := by
  cases r with
  | ok x => exact hk x
  | error msg => exact fun h => hr (congrArg Except.error (Except.error.inj h))

private theorem access_not_exhausted (a : UInt64) (n : Nat) : NotExhausted (checkAccess l a n) := by
  unfold checkAccess
  split
  · intro h; cases h
  · intro h
    have eq := Except.error.inj h
    have head := congrArg (fun str : String => str.toList.head?) eq
    simp only [toString, String.toList_append] at head
    change some 'o' = some 'i' at head
    contradiction

private theorem scalar_not_exhausted (e : Scalar) (defined : e.defined v = true) :
    NotExhausted (e.eval v l tag s) := by
  induction e generalizing s with
  | literal => intro h; cases h
  | read bits slot =>
    simp only [Scalar.defined, Option.isSome_iff_exists] at defined
    rw [Scalar.eval]
    cases get : v[slot]? with
    | none => rw [get] at defined; simp at defined
    | some x =>
      cases x with
      | none => rw [get] at defined; simp at defined
      | some => intro h; cases h
  | binary op a b ia ib =>
    simp only [Scalar.defined, Bool.and_eq_true] at defined
    rw [Scalar.eval]
    apply NotExhausted.bind (ia defined.1)
    intro pair
    apply NotExhausted.bind (ib defined.2)
    intro _ h; cases h
  | cast kind bits a ih =>
    rw [Scalar.eval]
    apply NotExhausted.bind (ih defined)
    intro _ h; cases h
  | fetch dst bytes a ih =>
    rw [Scalar.eval]
    apply NotExhausted.bind (ih defined)
    intro pair
    apply NotExhausted.bind (access_not_exhausted _ _)
    intro _
    apply NotExhausted.bind (fun h => Silmaril.Proofs.Machine.BNIL.Simulation.loadBytes_error_ne_fuel h rfl)
    intro _ h; cases h

private theorem step_not_exhausted (ready : i.ready v) : NotExhausted (i.step l tag v s) := by
  cases i with
  | set | setReg =>
    rw [Instruction.step]
    apply NotExhausted.bind (scalar_not_exhausted _ ready.1)
    intro _ h; cases h
  | store =>
    obtain ⟨addr, ok⟩ := ready.2
    simp only [Instruction.step, ok, bind, Except.bind]
    apply NotExhausted.bind (scalar_not_exhausted _ ready.1)
    intro pair
    apply NotExhausted.bind (access_not_exhausted _ _)
    intro _ h; cases h

theorem body_semantic (h : Body l tag v s body (.error msg)) :
    msg ≠ "instruction budget exhausted" := by
  induction body generalizing v s with
  | nil => cases h
  | cons i rest ih =>
    cases h with
    | next _ more => exact ih more
    | fault ready step =>
      intro eq
      subst msg
      exact step_not_exhausted ready step

theorem body_simple (body : List Instruction) : ∀ st ∈ emitBody body, Simple st := by
  intro st mem
  obtain ⟨i, _, member⟩ := List.mem_flatMap.mp mem
  cases i <;> simp only [Instruction.emit, List.mem_append, List.mem_singleton] at member
  all_goals
    rcases member with loaded | rfl
    · exact Scalar.simple _ _ loaded
    · trivial

end Silmaril.Machine.BNIL.Ninja
