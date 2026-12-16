module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Models
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Captures.Pure

/-! Relate post-tested feedback to the original pre-tested SCF budget. -/

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures.Proofs

open Silmaril.MLIR
open Silmaril.MLIR.SCF.IfWhile (LoopArm)
open _root_.SSA (Tree)
open SSA.TypeModel (Reach)
open Traces (outputs)

variable {O : Pure.OpSignature} (ev : Pure.Eval O) {I J : List Arith.Width}
  (l : LoopArm O I J) (x : Arith.Env I) (z : Arith.Env l.Captures)

local notation "M" => total ev
local notation "testAt" => test ev l x z
local notation "afterAt" => next ev l x z
local notation "tailAt" => finish ev l x z
local notation "steps" => fun p => outputs M (repeatStep M l x z p)

private def Reaches (v : Arith.Env l.State) (p : Arith.Env l.Payload) : Prop :=
  if (testAt v).1 then Reach steps ((testAt v).2, ()) (.inr (p, ()))
  else p = (testAt v).2

private theorem loop_outputs (v : Arith.Env l.State) (r : Result M (row J)) :
    r ∈ outputs M (loopTree M l x z (v, ())) ↔
      ∃ p, Reaches ev l x z v p ∧ r = answer ev (tailAt p) := by
  erw [loopTree, check_outputs]
  unfold Reaches
  cases (testAt v).1
  · simp only [Bool.false_eq_true, ↓reduceIte, exists_eq_left]
    erw [yield_outputs]; rfl
  · simp only [↓reduceIte]
    erw [Traces.outputs_bind, Traces.outputs_dagger]
    constructor
    · rintro ⟨⟨err, _⟩ | ⟨p, _⟩, h, ret⟩
      · exact err.elim
      · refine ⟨p, h, ?_⟩
        erw [Sum.elim_inr, yield_outputs] at ret
        exact ret
    · rintro ⟨p, h, eq⟩
      refine ⟨.inr (p, ()), h, ?_⟩
      erw [Sum.elim_inr, yield_outputs]; exact eq

private theorem run_succ (v : Arith.Env l.State) (n : Nat) :
    l.runLoop ev x z (n + 2) v =
      if (testAt v).1 then l.runLoop ev x z n (afterAt (testAt v).2)
      else some (tailAt (testAt v).2, n) := by
  erw [LoopArm.runLoop]
  unfold test
  cases l.before.eval ev SCF.Condition.eval ((v.append z).append x); rfl

private theorem reach_of_after (u p : Arith.Env l.Payload)
    (h : Reaches ev l x z (afterAt u) p) : Reach steps (u, ()) (.inr (p, ())) := by
  unfold Reaches at h
  split at h
  · rename_i yes
    refine .step ?_ h
    erw [repeat_outputs, decideStep, ite_eq_left yes]; rfl
  · rename_i no
    subst p
    refine .done ?_
    erw [repeat_outputs, decideStep, ite_eq_right no]; rfl

private theorem reaches_of_budget (n : Nat) (v : Arith.Env l.State) {y : Arith.Env J} {rest : Nat}
    (h : l.runLoop ev x z n v = some (y, rest)) :
    ∃ p, Reaches ev l x z v p ∧ y = tailAt p := by
  match n with
  | 0 | 1 => cases h
  | n + 2 =>
    rw [run_succ] at h
    unfold Reaches
    split at h
    · rename_i yes
      obtain ⟨p, hp, eq⟩ := reaches_of_budget n _ h
      exact ⟨p, by rw [ite_eq_left yes]; exact reach_of_after ev l x z _ p hp, eq⟩
    · rename_i no
      exact ⟨_, by rw [ite_eq_right no], (congrArg Prod.fst (Option.some.inj h)).symm⟩

private theorem budget_of_reach {a : Point M l.Payload} {b : Exit M l.Payload}
    (h : Reach steps a b) (p : Arith.Env l.Payload) (hb : b = .inr (p, ())) (rest : Nat) :
    ∃ n, l.runLoop ev x z n (afterAt a.1) = some (tailAt p, rest) := by
  induction h with
  | @done a b step =>
    obtain ⟨u, _⟩ := a
    erw [repeat_outputs, Set.mem_singleton_iff, decideStep, hb] at step
    split at step
    · cases step
    · rename_i no
      have eq : p = (testAt (afterAt u)).2 := congrArg Prod.fst (Sum.inr.inj (Sum.inl.inj step))
      refine ⟨rest + 2, ?_⟩
      erw [run_succ, ite_eq_right no, ← eq]
  | @step a a' b step _ ih =>
    obtain ⟨u, _⟩ := a
    erw [repeat_outputs, Set.mem_singleton_iff, decideStep] at step
    split at step
    · rename_i yes
      obtain ⟨n, enough⟩ := ih hb
      refine ⟨n + 2, ?_⟩
      erw [run_succ, ite_eq_left yes]
      rw [Sum.inr.inj step] at enough
      exact enough
    · cases step

private theorem budget_of_reaches (v : Arith.Env l.State) (p : Arith.Env l.Payload)
    (h : Reaches ev l x z v p) (rest : Nat) :
    ∃ n, l.runLoop ev x z n v = some (tailAt p, rest) := by
  unfold Reaches at h
  split at h
  · rename_i yes
    obtain ⟨n, enough⟩ := budget_of_reach ev l x z h p rfl rest
    exact ⟨n + 2, by rw [run_succ, ite_eq_left yes]; exact enough⟩
  · rename_i no
    exact ⟨rest + 2, by rw [run_succ, ite_eq_right no, h]⟩

/-- Quantifying over the unused budget lets the caller reserve
a tick for the enclosing continuation. -/
theorem loop_budget (v : Arith.Env l.State) (r : Result M (row J)) (rest : Nat) :
    r ∈ outputs M (loopTree M l x z (v, ())) ↔
      ∃ n y, l.runLoop ev x z n v = some (y, rest) ∧ r = answer ev y := by
  rw [loop_outputs]
  constructor
  · rintro ⟨p, h, rfl⟩
    obtain ⟨n, eq⟩ := budget_of_reaches ev l x z v p h rest
    exact ⟨n, _, eq, rfl⟩
  · rintro ⟨n, y, h, rfl⟩
    obtain ⟨p, hit, rfl⟩ := reaches_of_budget ev l x z n v h
    exact ⟨p, hit, rfl⟩

end Silmaril.MLIRSSA.Ordered.Loops.Captures.Proofs
