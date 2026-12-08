module

public import Silmaril.Machine.BNIL.VeIRLocals
public import Silmaril.Proofs.Machine.BNIL.Plan

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.Simulation

open Silmaril.Machine.BNIL VeIR.Plan

/-- Static evidence for the selected predecessor. Each phi reads a valid
    slot, even when that slot is uninitialized at run time. -/
def ValidPhis (locals prev : Nat) (phis : List Phi) : Prop :=
  ∀ phi ∈ phis, phi.dst < locals ∧
    ∃ src, phi.incoming.find? (·.1 == prev) = some (prev, src) ∧ src < locals

private def putLocal (out : Heap) (base i : Nat) (v flag : UInt64) : Heap :=
  (out.put (valSlot base i) v).put (initSlot base i) flag

private theorem putLocal_same (out : Heap) (base i : Nat) (v flag : UInt64) :
    putLocal out base i v flag (valSlot base i) = some v ∧
    putLocal out base i v flag (initSlot base i) = some flag := by
  simp [putLocal, Heap.put, valSlot, initSlot]

private theorem putLocal_ne (out : Heap) (base i j : Nat) (v flag : UInt64) (hne : i ≠ j) :
    putLocal out base i v flag (valSlot base j) = out (valSlot base j) ∧
    putLocal out base i v flag (initSlot base j) = out (initSlot base j) := by
  unfold putLocal Heap.put valSlot initSlot
  constructor <;> split <;> first | omega | split <;> first | omega | rfl

private theorem putLocal_outside {n i : Nat} (out : Heap) (base : Nat) (v flag : UInt64)
    (hi : i < n) :
    Unchanged out (putLocal out base i v flag) base (base + 2 * n) := by
  intro j hj
  unfold putLocal Heap.put valSlot initSlot
  split <;> first | omega | split <;> first | omega | rfl

private theorem putLocal_locals {out : Heap} {base i : Nat} {vars : Array (Option UInt64)}
    {v : UInt64} {src : Option UInt64}
    (locals : Locals out base vars) (hi : i < vars.size)
    (same : ∀ x, src = some x → v = x) :
    Locals (putLocal out base i v (truth src.isSome)) base (vars.set! i src) := by
  intro j hj
  rw [Array.size_set!] at hj
  by_cases he : i = j
  · subst j
    have h := putLocal_same out base i v (truth src.isSome)
    simp only [getElem!_def, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds,
      ite_true, hi]
    exact ⟨v, h.1, h.2, same⟩
  · have h := putLocal_ne out base i j v (truth src.isSome) he
    simp only [h.1, h.2, getElem!_def, Array.set!_eq_setIfInBounds,
      Array.getElem?_setIfInBounds, he, ite_false]
    simpa only [getElem!_def] using locals j hj

private theorem write_cons {size i : Nat} {h : Heap} {v : Word} {word : UInt64}
    (hs : size < 2^64) (hi : i < size) (read : v.eval h = .ok word)
    (out : Heap) (rest : List Write) :
    evalWrites size h out ((num i, v) :: rest) = evalWrites size h (out.put i word) rest := by
  have hi' : i.toUInt64.toNat = i := toNat_word (Nat.lt_trans hi hs)
  rw [evalWrites, eval_num]
  simp only [bind, Except.bind, read, hi', hi, ite_true]

private theorem localWrites_eval {size base i : Nat} {h : Heap} {value flag : Word}
    {word init : UInt64} (hs : size < 2^64) (fits : base + 2 * (i + 1) ≤ size)
    (read : value.eval h = .ok word) (valid : flag.eval h = .ok init) (out : Heap) :
    evalWrites size h out (localWrites base i value flag) =
      .ok (putLocal out base i word init) := by
  rw [localWrites, write_cons hs (by unfold valSlot; omega) read,
    write_cons hs (by unfold initSlot; omega) valid]
  rfl

/-- One assignment updates exactly the designated value and flag. The input
    expression can refer to any cell in the original heap. -/
theorem setLocal_sound {size base dst : Nat} {h : Heap} {vars : Array (Option UInt64)}
    {v : Word} {word : UInt64} (hs : size < 2^64) (fits : base + 2 * vars.size ≤ size)
    (locals : Locals h base vars) (dstBound : dst < vars.size) (read : v.eval h = .ok word) :
    ∃ h', evalWrites size h h (setLocal base dst v) = .ok h' ∧
      Locals h' base (vars.set! dst (some word)) ∧ Unchanged h h' base (base + 2 * vars.size) := by
  refine ⟨putLocal h base dst word 1, ?_, ?_, putLocal_outside h base word 1 dstBound⟩
  · exact localWrites_eval hs (by omega) read (eval_num h 1) h
  · exact putLocal_locals locals dstBound (by simp)

private theorem clear_eval {size base n : Nat} (hs : size < 2^64) (fits : base + 2 * n ≤ size)
    (h : Heap) :
    ∃ out, evalWrites size h h
        ((List.range n).flatMap fun i => localWrites base i (num 0) (num 0)) = .ok out ∧
      (∀ i, i < n → out (valSlot base i) = some 0 ∧ out (initSlot base i) = some 0) ∧
      Unchanged h out base (base + 2 * n) := by
  induction n with
  | zero => exact ⟨h, rfl, by simp, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨out, done, cleared, same⟩ := ih (by omega)
    refine ⟨putLocal out base n 0 0, ?_, ?_, ?_⟩
    · rw [List.range_succ, List.flatMap_append, evalWrites_append, done,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact localWrites_eval hs fits (eval_num h 0) (eval_num h 0) out
    · intro i hi
      by_cases he : n = i
      · subst i
        exact putLocal_same out base n 0 0
      · have other := putLocal_ne out base n i 0 0 he
        rw [other.1, other.2]
        exact cleared i (by omega)
    · exact Unchanged.trans (fun i hi => same i (by omega))
        (putLocal_outside out base 0 0 (Nat.lt_succ_self n))

private theorem params_eval {size base : Nat} {h out : Heap} {vars : Array (Option UInt64)}
    {ps : List Nat} {args : List Word} {words : List UInt64}
    (hs : size < 2^64) (fits : base + 2 * vars.size ≤ size) (locals : Locals out base vars)
    (params : ∀ i ∈ ps, i < vars.size) (arity : ps.length = words.length)
    (argsEval : args.mapM (Scalar.eval h) = .ok words) :
    let next := (ps.zip words).foldl (fun a (i, x) => a.set! i (some x)) vars
    ∃ out', evalWrites size h out
        ((ps.zip args).flatMap fun (i, arg) => setLocal base i arg) = .ok out' ∧
      next.size = vars.size ∧ Locals out' base next ∧ Unchanged out out' base (base + 2 * vars.size) := by
  induction ps generalizing out vars args words with
  | nil => exact ⟨out, rfl, rfl, locals, fun _ _ => rfl⟩
  | cons i ps ih =>
    cases args with
    | nil =>
      rw [List.mapM_nil] at argsEval
      cases argsEval
      contradiction
    | cons arg args =>
      rw [List.mapM_cons] at argsEval
      cases hv : arg.eval h with
      | error => rw [hv] at argsEval; cases argsEval
      | ok word =>
        cases hw : args.mapM (Scalar.eval h) with
        | error => rw [hv, hw] at argsEval; cases argsEval
        | ok ws =>
          rw [hv, hw] at argsEval
          cases argsEval
          have hi := params i (List.mem_cons_self)
          have upd : Locals (putLocal out base i word 1) base (vars.set! i (some word)) :=
            putLocal_locals locals hi (by simp)
          obtain ⟨out', done, sized, new, same⟩ := ih
            (by rw [Array.size_set!]; exact fits) upd
            (fun j hj => by rw [Array.size_set!]; exact params j (List.mem_cons_of_mem _ hj))
            (by simpa using arity) hw
          rw [Array.size_set!] at sized same
          refine ⟨out', ?_, sized, new, (putLocal_outside out base word 1 hi).trans same⟩
          rw [List.zip_cons_cons, List.flatMap_cons, evalWrites_append]
          dsimp only
          rw [setLocal,
            localWrites_eval hs (by omega) hv (eval_num h 1)]
          exact done

/-- The same parameter-slot fold initializes the frame in `entry` and the
    target slice. No assumption on the initial contents of that slice is
    needed. The input values can themselves depend on the incoming heap. -/
theorem enter_sound {size base id : Nat} {h : Heap} {p : Program} {fn : Function}
    {args : List Word} {words : List UInt64} {first : Block}
    (hs : size < 2^64) (fits : base + 2 * fn.locals ≤ size)
    (params : ∀ i ∈ fn.params, i < fn.locals) (arity : fn.params.length = words.length)
    (argsEval : args.mapM (Scalar.eval h) = .ok words)
    (getFn : p.functions[id]? = some fn) (getFirst : fn.blocks[0]? = some first) :
    ∃ vars h', entry p id words = .ok ⟨fn, first.label, none, 0, vars⟩ ∧
      vars.size = fn.locals ∧ evalWrites size h h (enter base fn args) = .ok h' ∧
      Locals h' base vars ∧ Unchanged h h' base (base + 2 * fn.locals) := by
  obtain ⟨out, reset, cleared, same⟩ := clear_eval hs fits h
  have fresh : Locals out base (Array.replicate fn.locals none) := by
    intro i hi
    have hi' := cleared i (by simpa using hi)
    rw [getElem!_pos (Array.replicate fn.locals (none : Option UInt64)) i hi, Array.getElem_replicate]
    exact ⟨0, hi'.1, hi'.2, by simp⟩
  obtain ⟨out', done, sized, new, same'⟩ := params_eval hs (by simpa using fits) fresh
    (fun i hi => by simpa using params i hi) arity argsEval
  rw [Array.size_replicate] at sized same'
  refine ⟨_, out', ?_, sized, ?_, new, same.trans same'⟩
  · simp only [entry, getFn, getFirst, arity, beq_self_eq_true, ite_true]
    rfl
  · rw [enter, evalWrites_append, reset]
    exact done

private def phiBody (prev : Nat) (source : Array (Option UInt64)) (phi : Phi)
    (acc : Array (Option UInt64)) : Except String (ForInStep (Array (Option UInt64))) := do
  let some (_, slot) := phi.incoming.find? (·.1 == prev) | throw "missing phi edge"
  return .yield (acc.set! phi.dst source[slot]!)

private theorem phis_eval {size base prev : Nat} {h out : Heap}
    {source acc : Array (Option UInt64)} {phis : List Phi} (hs : size < 2^64)
    (fits : base + 2 * source.size ≤ size) (locals : Locals h base source)
    (wf : ValidPhis source.size prev phis) (accSize : acc.size = source.size)
    (current : Locals out base acc) :
    ∃ vars h', forIn phis acc (phiBody prev source) = .ok vars ∧ vars.size = source.size ∧
      evalWrites size h out (copyPhis base prev phis) = .ok h' ∧
      Locals h' base vars ∧ Unchanged out h' base (base + 2 * source.size) := by
  induction phis generalizing acc out with
  | nil => exact ⟨acc, out, rfl, accSize, rfl, current, fun _ _ => rfl⟩
  | cons phi phis ih =>
    obtain ⟨hdst, src, find, hsrc⟩ := wf phi List.mem_cons_self
    obtain ⟨word, hv, hi, correct⟩ := locals src hsrc
    have read := eval_cell (by unfold valSlot; omega) hv
    have init := eval_cell (by unfold initSlot; omega) hi
    have upd := putLocal_locals current (i := phi.dst) (by omega) correct
    obtain ⟨vars, h', applied, sized, done, new, same⟩ := ih
      (fun p hp => wf p (List.mem_cons_of_mem _ hp))
      (by rw [Array.size_set!, accSize]) upd
    refine ⟨vars, h', ?_, sized, ?_, new, (putLocal_outside out base _ _ hdst).trans same⟩
    · rw [List.forIn_cons]
      have first : phiBody prev source phi acc =
          .ok (.yield (acc.set! phi.dst source[src]!)) := by
        simp only [phiBody, find]
        rfl
      rw [first]
      exact applied
    · rw [copyPhis, List.flatMap_cons, evalWrites_append]
      simp only [find]
      rw [localWrites_eval hs (by omega) read init]
      exact done

/-- The source and target read all incoming values and flags from the
    original frame. Earlier destinations cannot interfere with later reads,
    including cyclic copies and self edges. -/
theorem copyPhis_sound {size base prev : Nat} {h : Heap} {f : Frame} {block : Block}
    (hs : size < 2^64) (fits : base + 2 * f.vars.size ≤ size) (locals : Locals h base f.vars)
    (hp : f.prev = some prev) (wf : ValidPhis f.vars.size prev block.phis) :
    ∃ vars h', phiValues f block = .ok vars ∧ vars.size = f.vars.size ∧
      evalWrites size h h (copyPhis base prev block.phis) = .ok h' ∧
      Locals h' base vars ∧ Unchanged h h' base (base + 2 * f.vars.size) := by
  obtain ⟨vars, h', applied, rest⟩ := phis_eval hs fits locals wf rfl locals
  refine ⟨vars, h', ?_, rest⟩
  simp only [phiValues, hp, bind_pure]
  exact applied

end Silmaril.Proofs.Machine.BNIL.Simulation
