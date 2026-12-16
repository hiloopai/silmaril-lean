module

import Silmaril.SSA.IndexedLambdaSSA.Flat.Faults.Thms

/-! # Public clients for primitive outcomes, classified exits and packed paths -/

namespace Silmaril.SSA.IndexedLambdaSSA.Flat.Faults.Checks

open Silmaril.Isotope Flat.Infinite
open LambdaSSA.Resumption (Run startRegion doneRegion)
open LambdaSSA.Region (packedExitValue)
open LambdaSSA.FiniteCFG (packedExecutionRegion)

private def env : LambdaSSA.Semantics.Env Unit := fun _ => .unit
private def form {k : Nat} : Spelling .mixed k := .indexed (.inr rfl)
private def unit {n : Nat} : Operand .mixed Nat n := .tuple form Fin.elim0
private def reply (f : Nat) (_ : Value Unit) (s : Nat) (v : Value Unit) (t : Nat) :=
  f = 4 ∧ v = .unit ∧ t = s + 1
private def emit (f : Nat) (_ : Value Unit) (_ : Nat) (_ : Value Unit) (_ : Nat) := [f]

/-- After a successful call the second field requests opcode 9.
Projection discards that field, but cannot skip the request. -/
private def emptyGraph : FiniteCFG .mixed Nat 0 0 0 :=
  ⟨.switch form (.get form (0 : Fin 2) (.tuple (.binary (by decide))
    (fun i => .op (if i = 0 then 4 else 9) unit))) Fin.elim0, Fin.elim0⟩

private theorem offered : Invokes (record reply emit) env emptyGraph (0, []) 9 .unit (1, [4]) :=
  ⟨.entry, .refl, .inl (.let₂_arg (.pair_right (mid := (1, [4])) (value := .unit)
    (.op .unit ⟨⟨rfl, rfl, rfl⟩, rfl⟩) (.primitive .unit ⟨rfl, rfl, rfl⟩)))⟩

private theorem blocked : Blocked (record reply emit) (fun _ _ _ _ => False)
    (fun _ _ _ => False) 9 .unit (1, [4]) :=
  ⟨fun ⟨_, _, h⟩ => (by cases h.1.1), fun ⟨_, h⟩ => h, id⟩

example : Requests (record reply emit) env emptyGraph.pad.erase (0, []) 9 .unit (1, [4]) ∧
    Blocked (record reply emit) (fun _ _ _ _ => False) (fun _ _ _ => False) 9 .unit (1, [4]) :=
  (Padding.pad emptyGraph).blocked_iff.mpr ⟨offered, blocked⟩

/-- A different fault model can report an exceptional stop at the same
request and update state, without fabricating a successful response. -/
private def crash (f : Nat) (_ : Value Unit) (s t : Nat × List Nat) :=
  f = 9 ∧ t = (s.1 + 10, s.2 ++ [99])

example : LambdaSSA.Semantics.Region.Fault (record reply emit) crash env emptyGraph.pad.erase
    (0, []) (11, [4, 99]) :=
  (Padding.pad emptyGraph).fault_invokes_iff.mpr ⟨9, .unit, (1, [4]), offered, rfl, rfl⟩

/-- No opcode is invoked by a malformed empty elimination on unit. -/
private def invalid : FiniteCFG .mixed Nat 0 0 0 := ⟨.switch form unit Fin.elim0, Fin.elim0⟩

example (f : Nat) (a : Value Unit) (m : Nat) : ¬ Requests reply env invalid.pad.erase 0 f a m := by
  rintro run
  obtain ⟨x, _, h⟩ := (Padding.pad invalid).requests_iff.mp run
  cases x with
  | entry => have bad := (empty_switch_iff _ _ _).mp h; cases bad
  | block => obtain ⟨bad, _⟩ := h; exact Nat.not_lt_zero _ bad

/-- The unary body of the last arm faults after one internal transfer.
The other arms would exit. -/
private def selected : FiniteCFG .mixed Nat 1 1 0 where
  entry := .br 0 (.inj form (2 : Fin 3) unit)
  block _ := .switch form (.bv 0) (fun i : Fin 3 => if i = 2
    then .switch form (.bv 0) (fun _ : Fin 1 => .br 1 (.op 9 (.bv 0)))
    else .br 1 (.bv 0))

private def trace : Nat → Point Unit Nat
  | 0 => .entry
  | _ + 1 => .block 0 (.inr (.inr .unit)) 0

private theorem selected_prefix : Prefix (Transfer reply env selected 0) trace 1 :=
  ⟨rfl, fun i h => by
    have : i = 0 := by omega
    subst i
    exact ⟨by decide, .br (.inr (.inr .unit))⟩⟩

private theorem selected_call : AtPrimitive reply (fun f _ t => f = 9 ∧ t = 0) env selected 0 (trace 1) := by
  refine ⟨by decide, ?_⟩
  simp only [selected, LocalDivergence]
  exact .inr ⟨2, .unit, 0, .var, .inr ⟨0, .unit, 0, .var, .primitive .var ⟨rfl, rfl⟩⟩⟩

private def extra : Fin 1 → LambdaSSA.Flat Nat 3 1 := fun _ => .br 1 (.op 77 (.bv 0))

example : FaultAt reply (fun f _ t _ => f = 9 ∧ t = 0) env (appendBlocks selected 1 extra).entry.erase
    (fun i => ((appendBlocks selected 1 extra).block i).erase) 0 5 (trace 1) :=
  (((Padding.appendBlocks selected 1 extra).fault_prefix_iff trace).mpr ⟨selected_prefix, selected_call⟩).2

/-- The requested instruction may have both a successful response
and an abortive fault in a nondeterministic model. -/
private def either : FiniteCFG .mixed Nat 0 1 0 := ⟨.br 0 (.op 4 unit), Fin.elim0⟩

example : Run reply (startRegion env (either.expand 0).erase) 0 (doneRegion 0 .unit) 1 ∧
    LambdaSSA.Semantics.Region.Fault reply (fun _ _ _ t => t = 2) env (either.expand 0).erase 0 2 :=
  ⟨((Padding.expand either 0).exit_at_iff 0).mpr
    ⟨0, .unit, 1, .br (.op .unit ⟨rfl, rfl, rfl⟩), .exit 0 .unit 1⟩,
    (Padding.expand either 0).fault_iff.mpr ⟨.entry, .refl, .primitive .unit rfl⟩⟩

variable {τ : Type} [TypeFormers τ] [HasTy Nat τ] (A : τ)

/-- With a captured value and two blocks, the original loop jumps
to block one. The packed loop jumps to zero with a tagged value. -/
private def spin : FiniteCFG .indexed Nat 2 0 1 :=
  ⟨.br 1 (.bv 0), fun _ => .br 1 (.bv 1)⟩

private theorem spin_typed : (spin.expand 0).HasType (.snoc .nil A) (fun _ => A) Fin.elim0 :=
  ⟨.br .bv, fun _ => .br .bv⟩

private def spinning : Nat → Point Unit Nat
  | 0 => .entry
  | _ + 1 => .block 1 .unit 0

private theorem orbit : IsPath (Transfer reply env spin 0) spinning :=
  ⟨rfl, fun
    | 0 => ⟨by decide, .br .var⟩
    | _ + 1 => ⟨by decide, by decide, .br .var⟩⟩

example : IsPath (Packed.transfer reply env (spin_typed A) 0) (Packed.encode ∘ spinning) :=
  ((Padding.expand spin 0).packed_path_iff (spin_typed A) spinning).mpr orbit

example : ¬ IsPath (Packed.transfer reply env (spin_typed A) 0) spinning := by
  intro h
  obtain ⟨x, hx, _⟩ := (Padding.expand spin 0).packed_decode (spin_typed A) (h.reach 1)
  cases hx

example : ¬ Reach (Packed.transfer reply env (spin_typed A) 0) (.block 0 .unit 0) := by
  intro h
  obtain ⟨x, hx, _⟩ := (Padding.expand spin 0).packed_decode (spin_typed A) h
  cases hx

/-- Both exits have type A. Offset one is the exceptional exit.
An inserted block occupies the former position of the first exit. -/
private def raise : FiniteCFG .indexed Nat 1 2 1 :=
  ⟨.br 0 (.bv 0), fun _ => .br 2 (.bv 1)⟩

private def loop : Fin 1 → LambdaSSA.Flat Nat 4 2 := fun _ => .br 1 (.bv 0)

private theorem raise_typed :
    (appendBlocks raise 1 loop).HasType (.snoc .nil A) (fun _ => A) (fun _ => A) := by
  refine ⟨.br .bv, ?_⟩
  exact Fin.cases (.br .bv) (fun i => by rw [Fin.eq_zero i]; exact .br .bv)

private theorem raised : FiniteCFG.Eval reply env raise 0 1 .unit 0 :=
  ⟨0, .unit, 0, .br .var, .step 0 (.br .var) (.exit 1 .unit 0)⟩

example : Run reply (startRegion env (appendBlocks raise 1 loop).erase) 0 (doneRegion 1 .unit) 0 :=
  ((Padding.appendBlocks raise 1 loop).exit_at_iff 1).mpr raised

example : Run reply (startRegion env (packedExecutionRegion (raise_typed A))) 0
    (doneRegion 0 (.inr (.inl .unit))) 0 :=
  ((Padding.appendBlocks raise 1 loop).packed_exit_at_iff (raise_typed A) 1).mpr raised

example : ¬ Run reply (startRegion env (appendBlocks raise 1 loop).erase) 0 (doneRegion 2 .unit) 0 :=
  (Padding.appendBlocks raise 1 loop).no_invalid_exit le_rfl

/-- Faults in a selected packed block retain the state after the fault. -/
private def waiting : FiniteCFG .binary Nat 1 1 1 :=
  ⟨.br 0 (.bv 0), fun _ => .br 1 (.op 9 (.bv 0))⟩

private theorem waiting_typed :
    (waiting.expand 0).HasType (.snoc .nil (instrSrc (9 : Nat) : τ))
      (fun _ => instrSrc (9 : Nat)) (fun _ => instrTrg (9 : Nat)) :=
  ⟨.br .bv, fun _ => .br (.op .bv)⟩

example : LambdaSSA.Semantics.Region.Fault reply (fun f _ m t => f = 9 ∧ t = m + 10)
    env (packedExecutionRegion (waiting_typed (τ := τ))) 1 11 :=
  ((Padding.expand waiting 0).packed_fault_iff (waiting_typed (τ := τ))).mpr
    ⟨.block 0 .unit 1, .single ⟨by decide, .br .var⟩, by decide, by
      simp only [waiting, LocalDivergence]
      exact .primitive .var ⟨rfl, rfl⟩⟩

example (h : LambdaSSA.FiniteCFG Nat 1 2 1) :
    LambdaSSA.Region.Obs.{0, 0, 0} h.erase (appendBlocks (FiniteCFG.quote .binary h) 1 loop).erase :=
  Padding.native_append_obs h 1 loop

/-- A malformed outward jump in *raw* syntax is still a branch. -/
example : Run reply (startRegion env (.cfg (.br 8 .unit) 0 Fin.elim0)) 0 (doneRegion 8 .unit) 0 :=
  raw_exit (b := 0) Fin.elim0 8

end Silmaril.SSA.IndexedLambdaSSA.Flat.Faults.Checks
