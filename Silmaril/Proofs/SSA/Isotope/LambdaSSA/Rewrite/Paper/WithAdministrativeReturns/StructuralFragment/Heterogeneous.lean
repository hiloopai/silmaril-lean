module

import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.StructuralFragment.Thms
import Silmaril.Semantics.NondeterministicTrace.Finite.Thms

/-! # A heterogeneous caller packet and tagged primitive reply -/

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.StructuralFragment

open Silmaril Silmaril.Isotope Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open Paper.WithAdministrativeReturns Paper.WithAdministrativeReturns.StructuralFragment
open Acyclic (Code)
open LetCase.Structural.Finite (Shape Types)
open LetCase.Structural.Reply (run)
open LetSeq.StraightLine.Structural (Event Log model)
open Silmaril.Semantics.NondeterministicTrace (Finite)
open scoped LetCase.Structural.Finite LetSeq.StraightLine.Structural

local notation "Value" => LetCase.Structural.Finite.Value

set_option backward.isDefEq.respectTransparency false

private inductive Op where
  | probe
  | emit

private abbrev packet : Shape := .pair .unit (.sum .unit .unit)

private instance : LetCase.Structural.Finite.Signature Op where
  source _ := packet
  target
    | .probe => .sum .unit packet
    | .emit => .unit

private abbrev X := packet.ty
private abbrev U : Types := .unit
private abbrev exits : LCtx Types := [U, X]
private abbrev Output := packedExitType exits

private def query (older : Bool) : Fin 2 := if older then 1 else 0

private def sourceCode (wrapped older : Bool) : BlockFree (Φ := Op) exits [X] :=
  let arg : LetOperand (Φ := Op) [X, X] U :=
    .term (.op .emit (.var (query older).val)) (by cases older <;> exact .op (.var rfl))
  .case (.op .probe (.var 0)) (.op (.var (i := 0) rfl))
    (.ret 0 .unit rfl .unit)
    (.let₁ (if wrapped then .prefixUnit (.prefixUnit arg) else arg)
      (.ret 1 (.var 2) rfl (.var (i := 2) rfl)))

private def direct (older : Bool) : Packed Op X Output :=
  (sourceCode false older).packed false

private def nested (older : Bool) : Packed Op X Output :=
  (sourceCode true older).packed false

private def code (older : Bool) : Code Op (.snoc .nil X) Output :=
  .case ⟨.op .probe (.bv 0), .op .bv⟩
    (.br ⟨.inl .unit, .inl .unit⟩)
    (.let₁ ⟨.op .emit (.bv (query older)), by cases older <;> exact .op .bv⟩
      (.br ⟨.inr (.inl (.bv 2)), .inr (.inl .bv)⟩))

private theorem code_exact (older : Bool) : (code older).toSSA 0 = (direct older).region := by
  cases older <;> rfl

private abbrev Input : BoundCtx Types 1 := .snoc .nil X

private def original : Value X := ((), .inl ())
private def fresh : Value X := ((), .inr ())
private def env : Silmaril.Isotope.Semantics.BoundEnv Value Input :=
  Fin.cases original (fun i => i.elim0)

private def onRight (older : Bool) (reply : Value X) :=
  model.eval Op.emit (if older then original else reply) >>= fun _ =>
    (pure (.inr (.inl original)) : LetSeq.StraightLine.Structural.Trace Empty Op (Value Output))

private theorem code_run (older : Bool) :
    run (code older).toLetCase.2 env =
      (model.eval Op.probe original >>= Sum.elim (fun _ => pure (.inl ())) (onRight older)) := by
  cases older <;>
    simp only [code, Acyclic.Code.toLetCase, run, LetCase.LocallyNameless.Derivation.denote,
      query, env, pure_bind] <;>
    apply congrArg (fun k => model.eval Op.probe original >>= k) <;>
    funext reply <;> cases reply <;> rfl

private def probeEvent (reply : Value (.coprod U X)) : Event (α := Empty) (Φ := Op) :=
  ⟨.probe, original, reply⟩

private def emitEvent (arg : Value X) : Event (α := Empty) (Φ := Op) :=
  ⟨.emit, arg, ()⟩

private def rightLog : Log Empty Op :=
  FreeMonoid.of (probeEvent (.inr fresh)) * FreeMonoid.of (emitEvent original)

private def rightResult : Value Output := .inr (.inl original)

private theorem left_mem (older : Bool) :
    (Sum.inl (), FreeMonoid.of (probeEvent (.inl ()))) ∈ (run (code older).toLetCase.2 env).outcomes := by
  rw [code_run, Finite.mem_bind]
  exact ⟨.inl (), _, 1, ⟨.inl (), rfl⟩, by simp, mul_one _⟩

private theorem older_mem : (rightResult, rightLog) ∈ (run (code true).toLetCase.2 env).outcomes := by
  rw [code_run, Finite.mem_bind]
  refine ⟨.inr fresh, FreeMonoid.of (probeEvent (.inr fresh)), FreeMonoid.of (emitEvent original),
    ⟨.inr fresh, rfl⟩, ?_, rfl⟩
  change (rightResult, _) ∈ (onRight true fresh).outcomes
  rw [onRight, Finite.mem_bind]
  exact ⟨(), FreeMonoid.of (emitEvent original), 1, ⟨(), rfl⟩, by simp [rightResult], mul_one _⟩

private theorem fresh_absent : (rightResult, rightLog) ∉ (run (code false).toLetCase.2 env).outcomes := by
  rw [code_run, Finite.mem_bind]
  rintro ⟨reply, u, v, ⟨actual, reach⟩, suffix, join⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj reach
  have head : probeEvent actual = probeEvent (.inr fresh) :=
    (List.cons.inj (congrArg FreeMonoid.toList join)).1
  have tag : actual = .inr fresh := eq_of_heq (Event.mk.inj head).2.2
  subst actual
  change (rightResult, v) ∈ (onRight false fresh).outcomes at suffix
  rw [onRight, Finite.mem_bind] at suffix
  obtain ⟨_, v₁, v₂, ⟨_, reaches⟩, finish, tail⟩ := suffix
  obtain ⟨_, rfl⟩ := Prod.mk.inj reaches
  rw [Finite.outcomes_pure, Set.mem_singleton_iff] at finish
  have unitLog : v₂ = 1 := (Prod.mk.inj finish).2
  rw [unitLog, mul_one] at tail
  subst v
  have different : emitEvent fresh = emitEvent original :=
    (List.cons.inj (List.cons.inj (congrArg FreeMonoid.toList join)).2).1
  have impossible : fresh = original := eq_of_heq (Event.mk.inj different).2.1
  cases impossible

private theorem readback (a b : Bool)
    (same : ∀ ρ, run (code a).toLetCase.2 ρ = run (code b).toLetCase.2 ρ) : a = b := by
  cases a <;> cases b
  · rfl
  · exact False.elim (fresh_absent (same env ▸ older_mem))
  · exact False.elim (fresh_absent (same env ▸ older_mem))
  · rfl

private def source (wrapped older : Bool) : Packed Op X Output :=
  (sourceCode wrapped older).packed false

private def normalize (wrapped older : Bool) : Normalization (source wrapped older) :=
  (sourceCode wrapped older).normalization

private theorem normalized_emitted (staged older : Bool) :
    (normalize staged older).emitted = direct older := by
  cases staged <;> rfl

private theorem compiled_iff (s t a b : Bool) :
    (source s a).arrow = (source t b).arrow ↔ (source s a).CompiledEq (source t b) := by
  refine Normalization.arrow_eq_iff_compiled (.snoc .nil packet) (normalize s a) (normalize t b)
    (code a) (code b) ?_ ?_ a b (readback a b) ?_
  · rw [normalized_emitted]
    exact code_exact a
  · rw [normalized_emitted]
    exact code_exact b
  · rw [normalized_emitted, normalized_emitted]
    exact fun h => congrArg (fun older => (direct older).arrow) h

example : (nested true).region ≠ (direct true).region := by
  intro same
  cases same

example : (normalize true true).emitted.region = (normalize false true).emitted.region :=
  rfl

example : (nested true).arrow = (direct true).arrow :=
  (normalize true true).arrow_eq

example : (nested true).CompiledEq (direct true) :=
  (compiled_iff true false true true).mp (normalize true true).arrow_eq

example : (Sum.inl (), FreeMonoid.of (probeEvent (.inl ()))) ∈ ((nested true).trace env).outcomes := by
  change _ ∈ ((source true true).trace env).outcomes
  rw [(normalize true true).trace_at_code (code true) (code_exact true) env]
  exact left_mem true

example : (rightResult, rightLog) ∈ ((nested true).trace env).outcomes ∧
    (rightResult, rightLog) ∉ ((direct false).trace env).outcomes := by
  change (rightResult, rightLog) ∈ ((source true true).trace env).outcomes ∧
    (rightResult, rightLog) ∉ ((source false false).trace env).outcomes
  rw [(normalize true true).trace_at_code (code true) (code_exact true) env,
    (normalize false false).trace_at_code (code false) (code_exact false) env]
  exact ⟨older_mem, fresh_absent⟩

example : (nested true).arrow ≠ (direct false).arrow := by
  intro same
  apply Bool.noConfusion (readback true false (fun ρ => ?_))
  rw [← (normalize true true).trace_at_code (code true) (code_exact true) ρ,
    ← (normalize false false).trace_at_code (code false) (code_exact false) ρ]
  exact Packed.trace_eq_of_arrow same ρ

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.StructuralFragment
