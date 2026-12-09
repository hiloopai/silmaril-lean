module

public import Length.Shape
import Veir.Interpreter.Lemmas
import all Veir.Interpreter.Basic
import all Veir.IR.Basic

/-! Local evaluation of certified rows. Each operation uses VeIR's own
primitive. The simulation handles SSA lookup, runtime type checks and
the linked list of operation pointers in the upstream block interpreter. -/

namespace GhidraReplay.Length
open Veir

@[expose] public def Row.prim (r : Row) (vs : List RuntimeValue) (mem : MemoryState) :=
  interpretOp' r.kind.1 r.kind.2 r.types vs.toArray r.targets mem

@[expose] public def play (i : Nat) (env : Nat → Option RuntimeValue)
    (m : MemoryState) : List Row → Option (MemoryState × ControlFlowAction)
  | [] => none
  | r :: rs => do
    let vs ← r.inputs.mapM env
    match r.prim vs m with
    | .ok (xs, m', none) =>
      if xs.size = 1 ∧ r.types.size = 1 ∧ xs[0]!.Conforms r.types[0]! then
        play (i + 1) (fun j => if j = 7 + i then some xs[0]! else env j) m' rs
      else none
    | .ok (xs, m', some act) =>
      if xs.size = 0 ∧ r.types.size = 0 then some (m', act) else none
    | _ => none

variable {ctx : WfIRContext OpCode} {b : BlockPtr} {start : Nat}

private def Stored (env : Nat → Option RuntimeValue) (vars : VariableState ctx)
    (b : BlockPtr) (start : Nat) : Prop :=
  ∀ j x, env j = some x → vars.getVar? (slot b start j) = some x

private theorem gather {env : Nat → Option RuntimeValue} {vars : VariableState ctx}
    (st : Stored env vars b start) (slots : List Nat) (vs : List RuntimeValue)
    (ok : slots.mapM env = some vs) :
    (slots.map (slot b start)).mapM vars.getVar? = some vs := by
  induction slots generalizing vs with
  | nil => exact ok
  | cons j js ih =>
    cases hj : env j <;> cases ht : js.mapM env <;> simp [hj, ht] at ok
    simp [st j _ hj, ih _ ht, ← ok]

private theorem initial {vars : VariableState ctx} (hb : b.InBounds ctx.raw)
    (ht : b.getArgumentTypes! ctx.raw = abi) (args : Array RuntimeValue)
    (fits : RuntimeValue.ArrayConforms args abi) :
    ∃ v, vars.setArgumentValues? b args hb = some v ∧ Stored (fun i => args[i]?) v b start := by
  have hn : b.getNumArguments! ctx.raw = 7 := by
    rw [← BlockPtr.getArgumentTypes!.size_eq_getNumArguments!, ht]
    rfl
  have hsz : args.size = 7 := fits.1
  obtain ⟨v, set⟩ := (VariableState.setArgumentValues?_isSome_iff_conforms vars
    (blockInBounds := hb) (hsz.trans hn.symm)).mp (by
      intro j hj
      have hv := fits.2 j (by omega)
      rw [← ht, BlockPtr.getArgumentTypes!.getElem!_eq_getArgument hj] at hv
      exact hv)
  refine ⟨v, set, fun i x hi => ?_⟩
  obtain ⟨ok, rfl⟩ := Array.getElem?_eq_some_iff.mp hi
  rw [slot, ite_eq_left (show i < 7 by omega)]
  simpa [ok, BlockPtr.getArgument] using
    VariableState.getVar?_getArgument_of_setArgumentValues? (show i < b.getNumArguments! ctx.raw by omega) set

private theorem stored_next {env : Nat → Option RuntimeValue} {vars vars' : VariableState ctx}
    (st : Stored env vars b start) {i : Nat} {xs : Array RuntimeValue}
    {hp : (OperationPtr.mk (start + i)).InBounds ctx.raw}
    (size : (OperationPtr.mk (start + i)).getNumResults! ctx.raw = 1)
    (set : vars.setResultValues? ⟨start + i⟩ xs hp = some vars') :
    Stored (fun j => if j = 7 + i then some xs[0]! else env j) vars' b start := by
  intro j x hx
  rw [VariableState.getVar?_setResultValues? set]
  by_cases fresh : j = 7 + i
  · subst j
    simp [slot, size, show ¬ 7 + i < 7 by omega] at hx ⊢
    exact hx
  · simp only [fresh, ↓reduceIte] at hx
    have old := st j x hx
    by_cases h : j < 7
    · simpa [slot, h] using old
    · simpa [slot, h, show j - 7 ≠ i by omega] using old

private theorem install (s : InterpreterState ctx) (p : OperationPtr) (hp : p.InBounds ctx.raw)
    {r : Row} (kind : opKind p ctx.raw = r.kind) (types : p.getResultTypes! ctx.raw = r.types)
    (targets : p.getSuccessors! ctx.raw = r.targets)
    {vs : List RuntimeValue} (args : s.variables.getOperandValues p = some vs.toArray)
    {xs : Array RuntimeValue} {m : MemoryState} {act : Option ControlFlowAction}
    (prim : r.prim vs s.memory = .ok (xs, m, act)) (fits : RuntimeValue.ArrayConforms xs r.types) :
    ∃ v, s.variables.setResultValues? p xs hp = some v ∧
      interpretOp p s hp = .ok (⟨v, m⟩, act) := by
  rw [← types] at fits
  obtain ⟨v, set⟩ := (VariableState.setResultValues?_isSome_iff_conforms s.variables hp).mp fits
  refine ⟨v, set, interpretOp_some_iff.mpr ⟨_, _, m, v, args, ?_, set, rfl⟩⟩
  unfold Row.prim at prim
  rw [← kind, ← types, ← targets] at prim
  exact prim

private theorem present {p : OperationPtr} {op : OpView} (e : readOp ctx.raw p = some op) :
    p.InBounds ctx.raw := by
  apply Classical.byContradiction
  intro h
  simp [readOp, h] at e

private def Checked (c : IRContext OpCode) (b : BlockPtr) (start last i : Nat) (rs : List Row) :=
  let os := expectedOps b start last i rs
  readOps c os = os.map some

private theorem inBounds {r : Row} {rs : List Row} {last i : Nat}
    (c : Checked ctx.raw b start last i (r :: rs)) :
    (pointer start last i rs).InBounds ctx.raw := by
  exact present (List.cons.inj c).1

private theorem chain {rs : List Row} {last i : Nat} (c : Checked ctx.raw b start last i rs)
    {p : OperationPtr} (hp : p.InBounds ctx.raw) (head : first start last i rs = some p)
    (s : InterpreterState ctx) {env} (st : Stored env s.variables b start)
    {m : MemoryState} {act : ControlFlowAction} (done : play i env s.memory rs = some (m, act)) :
    ∃ v, interpretOpChain p s hp = .ok (⟨v, m⟩, act) := by
  induction rs generalizing i p s env with
  | nil => cases head
  | cons r rest ih =>
    simp only [first, Option.some.injEq] at head
    simp only [Checked, expectedOps, readOps, List.map_cons, List.cons.injEq, head] at c
    obtain ⟨op, cs⟩ := c
    simp only [readOp, ite_eq_left hp, Option.some.injEq, OpView.mk.injEq] at op
    obtain ⟨_, kind, types, deps, dest, next, _, _⟩ := op
    simp only [play] at done
    cases hv : r.inputs.mapM env with
    | none => simp [hv] at done
    | some vs =>
      have args : s.variables.getOperandValues p = some vs.toArray := by
        rw [VariableState.getOperandValues, deps, Array.mapM_eq_mapM_toList]
        simp [gather st r.inputs vs hv]
      simp only [hv] at done
      cases hs : r.prim vs s.memory with
      | fail _ | ub _ => simp [hs] at done
      | ok t =>
        obtain ⟨xs, mem, flow⟩ := t
        cases flow with
        | some action =>
          simp [hs] at done
          obtain ⟨⟨rfl, ht⟩, rfl, rfl⟩ := done
          have fits : RuntimeValue.ArrayConforms #[] r.types := by simp [RuntimeValue.ArrayConforms, ht]
          obtain ⟨v, _, step⟩ := install s p hp kind types dest args hs fits
          exact ⟨v, by rw [interpretOpChain, step]; rfl⟩
        | none =>
          simp [hs] at done
          obtain ⟨⟨hx, ht, conforms⟩, more⟩ := done
          have fits : RuntimeValue.ArrayConforms xs r.types := by
            refine ⟨hx.trans ht.symm, fun j hj => ?_⟩
            have : j = 0 := by omega
            subst j
            exact conforms
          obtain ⟨v, set, step⟩ := install s p hp kind types dest args hs fits
          have size : p.getNumResults! ctx.raw = 1 := by
            rw [← OperationPtr.getResultTypes!.size_eq_getNumResults!, types, ht]
          cases rest with
          | nil => cases more
          | cons r' tail =>
            change OperationPtr.mk (start + i) = p at head
            subst p
            let q := pointer start last (i + 1) tail
            have hq : q.InBounds ctx.raw := inBounds cs
            obtain ⟨v', run⟩ := ih cs hq rfl ⟨v, mem⟩ (stored_next st size set) more
            refine ⟨v', ?_⟩
            rw [interpretOpChain, step]
            simp only [bind]
            rw [OperationPtr.getNextOp!_eq_getNextOp hp] at next
            change _ = some q at next
            split <;> grind only

public theorem transfer {rs : List Row} {last : Nat} {next : Option BlockPtr}
    (c : readBlock ctx.raw b (expectedOps b start last 0 rs) =
      some ⟨b, abi, first start last 0 rs, next, (expectedOps b start last 0 rs).map some⟩)
    (hb : b.InBounds ctx.raw) (s : InterpreterState ctx) (args : Array RuntimeValue)
    (fits : RuntimeValue.ArrayConforms args abi) {act : ControlFlowAction}
    (done : play 0 (fun i => args[i]?) s.memory rs = some (s.memory, act)) :
    ∃ s', s'.memory = s.memory ∧ interpretBlock b args s hb = .ok (s', act) := by
  simp only [readBlock, ite_eq_left hb, Option.some.injEq, BlockView.mk.injEq] at c
  obtain ⟨_, types, head, _, cs⟩ := c
  obtain ⟨v, set, st⟩ := initial (vars := s.variables) (start := start) hb types args fits
  cases rs with
  | nil => cases done
  | cons r rest =>
    let p := pointer start last 0 rest
    have hp : p.InBounds ctx.raw := inBounds cs
    obtain ⟨v', run⟩ := chain cs hp rfl ⟨v, s.memory⟩ st done
    refine ⟨⟨v', s.memory⟩, rfl, ?_⟩
    rw [interpretBlock, set]
    simp only [bind, liftM, monadLift, MonadLift.monadLift]
    rw [BlockPtr.getFirstOp!_eq_getFirstOp hb] at head
    change _ = some p at head
    split <;> grind only

end GhidraReplay.Length
