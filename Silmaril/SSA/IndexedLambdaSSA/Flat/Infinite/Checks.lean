module

import Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite.Thms

/-! # Silent, effectful, stuck and nondeterministic executions through the public API -/

namespace Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite.Checks

open Silmaril.Isotope

private def env : LambdaSSA.Semantics.Env Unit := fun _ => .unit
private def form {k : Nat} : Spelling .mixed k := .indexed (.inr rfl)
private def unit {n : Nat} : Operand .mixed Nat n := .tuple form Fin.elim0
private def tick (_ : Nat) (_ : Value Unit) (s : Nat) (v : Value Unit) (t : Nat) :=
  v = .unit ∧ t = s + 1
private def emit (f : Nat) (_ : Value Unit) (_ : Nat) (_ : Value Unit) (_ : Nat) := [f]

/-- Only the entry emits. The path continues forever with a constant history. -/
private def once : FiniteCFG .mixed Nat 1 0 0 :=
  ⟨.br 0 (.op 42 unit), fun _ => .br 0 (.bv 0)⟩

private def quiet : Nat → Point Unit (Nat × List Nat)
  | 0 => .entry
  | _ + 1 => .block 0 .unit (1, [42])

private theorem once_path : IsPath (Transfer (record tick emit) env once (0, [])) quiet :=
  ⟨rfl, fun
    | 0 => ⟨by decide, .br (.op .unit ⟨⟨rfl, rfl⟩, rfl⟩)⟩
    | _ + 1 => ⟨by decide, by decide, .br .var⟩⟩

example : IsPath (NativeTransfer (record tick emit) env (once.expand 0) (0, [])) quiet :=
  ((Padding.expand once 0).path_iff quiet).mpr once_path

/-- The last of three arms executes two primitives. Projection discards
the second result but preserves both effects. -/
private def busy : FiniteCFG .mixed Nat 1 1 0 where
  entry := .br 0 unit
  block _ := .switch form (.inj form (2 : Fin 3) (.bv 0)) (fun i : Fin 3 =>
    if i = 2 then .br 0 (.get form (0 : Fin 2)
      (.tuple (.binary (by decide)) (fun j => .op j.val (.bv 0)))) else .br 1 (.bv 0))

private def log : Nat → List Nat
  | 0 => []
  | k + 1 => (log k ++ [0]) ++ [1]

private def active : Nat → Point Unit (Nat × List Nat)
  | 0 => .entry
  | k + 1 => .block 0 .unit (2 * k, log k)

private theorem active_path : IsPath (Transfer (record tick emit) env busy (0, [])) active :=
  ⟨rfl, fun
    | 0 => ⟨by decide, .br .unit⟩
    | k + 1 => ⟨by decide, by decide, .switch 2 (.inr (.inr .var)) (.br (.let₂
        (.pair (.op (s₂ := (2 * k + 1, log k ++ [0])) .var ⟨⟨rfl, rfl⟩, rfl⟩)
          (.op (value := .unit) .var ⟨⟨rfl, rfl⟩, rfl⟩)) .var))⟩⟩

private def extra : Fin 2 → LambdaSSA.Flat Nat 4 1 := fun _ => .br 1 (.op 99 (.bv 0))

example : IsPath (NativeTransfer (record tick emit) env (appendBlocks busy 1 extra) (0, [])) active :=
  ((Padding.appendBlocks busy 1 extra).path_iff active).mpr active_path

example (k : Nat) : (active (k + 1)).history.length = 2 * k := by
  change (log k).length = _
  induction k with
  | zero => rfl
  | succ k ih => simp [log, ih, Nat.mul_succ]

example (a : Value Unit) (t : Nat) :
    ¬ Reach (NativeTransfer tick env (appendBlocks busy 1 extra) 0) (.block 1 a t) :=
  fun h => Nat.lt_irrefl 1 ((Padding.appendBlocks busy 1 extra).inBounds h)

/-- The pad loop really would diverge if entered. Its existence gives
no evidence for divergence from the original entry. -/
private def stuck : FiniteCFG .mixed Nat 0 0 0 :=
  ⟨.switch form unit Fin.elim0, Fin.elim0⟩

example : LambdaSSA.Semantics.Diverges tick
    (.follow env (fun i => (stuck.pad.block i).erase) 0 .unit 0) :=
  LambdaSSA.Semantics.follow_self_loop env .unit 0

example (prim : Nat → Value Unit → Nat → Prop) :
    (¬ ∃ i v t, LambdaSSA.Semantics.Region.Eval tick env stuck.pad.erase 0 i v t) ∧
    ¬ LambdaSSA.Semantics.External.Diverges tick prim (.region env stuck.pad.erase 0) := by
  refine ⟨fun ⟨_, _, _, h⟩ => stuck.pad_no_exit h, fun h => ?_⟩
  have bad := (empty_switch_iff _ _ _).mp ((pad_external_iff stuck).mp h)
  cases bad

/-- Empty elimination can still perform an effect and reach a divergent
call. The test sees the exact history at invocation. -/
private def blocked : FiniteCFG .mixed Nat 0 0 0 :=
  ⟨.switch form (.op 9 (.op 4 unit)) Fin.elim0, Fin.elim0⟩

private def stop (f : Nat) (_ : Value Unit) (s : Nat × List Nat) := f = 9 ∧ s = (1, [4])

example : LambdaSSA.Semantics.External.Diverges (record tick emit) stop
    (.region env blocked.pad.erase (0, [])) ∧
    ¬ LambdaSSA.Semantics.Diverges (record tick emit) (.region env blocked.pad.erase (0, [])) :=
  ⟨(pad_external_iff blocked).mpr (.inl (.primitive (mid := (1, [4])) (value := .unit)
    (.op .unit ⟨⟨rfl, rfl⟩, rfl⟩) ⟨rfl, rfl⟩)), pad_no_internal blocked⟩

/-- A completed jump, then a unary arm whose primitive diverges.
The opcode has no successful transition. -/
private def waiting : FiniteCFG .unaryBinary Nat 1 1 1 :=
  ⟨.br 0 (.bv 0), fun _ => .switch .unary (.bv 0) (fun _ => .br 1 (.op 9 (.bv 0)))⟩

private def missing (_ : Nat) (_ : Value Unit) (_ : Nat) (_ : Value Unit) (_ : Nat) := False

private theorem call_reached : ReachesPrimitive missing (fun f _ _ => f = 9) env waiting 0 := by
  refine ⟨.block 0 .unit 0, .single ⟨by decide, .br .var⟩, by decide, ?_⟩
  simp only [waiting, LocalDivergence]
  exact .inr ⟨0, .unit, 0, .var, .primitive .var rfl⟩

example : LambdaSSA.Semantics.External.Diverges missing (fun f _ _ => f = 9)
    (.region env (waiting.expand 0).erase 0) :=
  (Padding.expand waiting 0).external_iff.mpr (.inr call_reached)

/-- With no certificate and no successful transition, an instruction
can be stuck even when the graph has an exit. -/
private def pending : FiniteCFG .mixed Nat 0 1 0 := ⟨.br 0 (.op 9 unit), Fin.elim0⟩

example : ¬ ∃ i v t, FiniteCFG.Eval missing env pending 0 i v t := by
  rintro ⟨_, _, _, _, _, _, jump, _⟩
  cases jump with | br h => cases h with | op _ call => exact call

example : ¬ LambdaSSA.Semantics.External.Diverges missing (fun _ _ _ => False)
    (.region env (pending.expand 0).erase 0) :=
  fun h => no_local _ ((Padding.expand pending 0).no_blocks_external_iff.mp h)

/-- Nondeterminism permits a finite exit and an infinite path from the
same input. Extra blocks must not intercept the exit. -/
private def fork : FiniteCFG .mixed Nat 1 1 0 :=
  ⟨.switch form (.op 0 unit) (fun j : Fin 2 => .br j (.bv 0)), fun _ => .br 0 (.bv 0)⟩

private def choose (_ : Nat) (_ : Value Unit) (s : Nat) (v : Value Unit) (t : Nat) :=
  (v = .inl .unit ∨ v = .inr .unit) ∧ t = s

private theorem fork_returns : FiniteCFG.Eval choose env fork 0 0 .unit 0 :=
  ⟨1, .unit, 0, .switch 1 (.op .unit ⟨.inr rfl, rfl⟩) (.br .var), .exit 0 .unit 0⟩

private def backedge : Nat → Point Unit Nat
  | 0 => .entry
  | _ + 1 => .block 0 .unit 0

private theorem fork_runs : RunsForever choose env fork 0 :=
  ⟨backedge, rfl, fun
    | 0 => ⟨by decide, .switch 0 (.op .unit ⟨.inl rfl, rfl⟩) (.br .var)⟩
    | _ + 1 => ⟨by decide, by decide, .br .var⟩⟩

example : LambdaSSA.Semantics.Region.Eval choose env (appendBlocks fork 2 extra).erase 0 0 .unit 0 ∧
    LambdaSSA.Semantics.Diverges choose (.region env (appendBlocks fork 2 extra).erase 0) :=
  ⟨(Padding.appendBlocks fork 2 extra).eval_iff.mpr ⟨0, rfl, fork_returns⟩,
    (Padding.appendBlocks fork 2 extra).internal_iff.mpr fork_runs⟩

open LambdaSSA.Semantics.Interaction.Typed.Ordered

/-- Even for a typed table with empty inputs to the switch, an arbitrary
raw environment cannot make the inserted block reachable. -/
private def emptyTable {κ : Type 1} (P : FlatInstitution.Signature.{0,0} κ) :
    Entry.Table .indexed P (.snoc .nil .empty) (Fin.elim0 : Fin 0 → Ty κ) where
  blocks := 0
  internal := Fin.elim0
  code := ⟨.switch (.indexed (.inl rfl)) (.bv 0) Fin.elim0, Fin.elim0⟩
  typed := ⟨.switch Fin.elim0 (.var rfl) (fun i => i.elim0), fun i => i.elim0⟩

example {κ : Type 1} (P : FlatInstitution.Signature.{0,0} κ)
    (instr : P.Instr → Value Unit → Nat → Value Unit → Nat → Prop) (a : Value Unit) (s : Nat) :
    ¬ Reach (NativeTransfer instr env (emptyTable P).expand.code 0) (.block 0 a s) :=
  fun h => Nat.lt_irrefl 0 ((emptyTable P).padding.inBounds h)

end Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite.Checks
