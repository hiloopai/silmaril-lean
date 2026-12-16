module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Faults.Defs

/-! # Reflect a reachable request through the pending native frames -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Faults

open Silmaril.Isotope LambdaSSA.Resumption LambdaSSA.Semantics
open Silmaril.SSA.IndexedLambdaSSA.Flat.Faults

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w}
  (instr : Φ → Value α → σ → Value α → σ → Prop) (faults : Φ → Value α → σ → σ → Prop) (t : σ)

private def regionFrame : RegionCont α Φ → Nat → Value α → σ → Prop
  | .halt, _, _, _ => False
  | .cfg env _ rows k, i, a, s =>
    Region.FollowFault instr faults env rows i a s t ∨
    ∃ j v m, Region.Follow instr env rows i a s j v m ∧ regionFrame k j v m

private def regionRun (env : Env α) (r : LambdaSSA.Region Φ) (k : RegionCont α Φ) (s : σ) :=
  Region.Fault instr faults env r s t ∨
    ∃ j v m, Region.Eval instr env r s j v m ∧ regionFrame instr faults t k j v m

private def termRun (env : Env α) (a : LambdaSSA.Tm Φ) (next : Value α → σ → Prop) (s : σ) :=
  Tm.Fault instr faults env a s t ∨ ∃ v m, Tm.Eval instr env a s v m ∧ next v m

private def termFrame : TermCont α Φ → Value α → σ → Prop
  | .halt, _, _ | .abort, _, _ => False
  | .op f k, v, s => faults f v s t ∨ ∃ y m, instr f v s y m ∧ termFrame k y m
  | .let₁ env a k, v, s => termRun instr faults t (extend env v) a (termFrame k) s
  | .pairLeft env a k, v, s => termRun instr faults t env a (fun y => termFrame k (.pair v y)) s
  | .pairRight v k, y, s => termFrame k (.pair v y) s
  | .let₂ env a k, v, s => ∃ x y, v = .pair x y ∧
      termRun instr faults t (extend (extend env x) y) a (termFrame k) s
  | .inl k, v, s => termFrame k (.inl v) s
  | .inr k, v, s => termFrame k (.inr v) s
  | .case env a b k, v, s =>
      (∃ x, v = .inl x ∧ termRun instr faults t (extend env x) a (termFrame k) s) ∨
      (∃ x, v = .inr x ∧ termRun instr faults t (extend env x) b (termFrame k) s)
  | .br i k, v, s => regionFrame instr faults t k i v s
  | .regionLet₁ env r k, v, s => regionRun instr faults t (extend env v) r k s
  | .regionLet₂ env r k, v, s => ∃ x y, v = .pair x y ∧
      regionRun instr faults t (extend (extend env x) y) r k s
  | .regionCase env l r k, v, s =>
      (∃ x, v = .inl x ∧ regionRun instr faults t (extend env x) l k s) ∨
      (∃ x, v = .inr x ∧ regionRun instr faults t (extend env x) r k s)

private def pending : Control α Φ → σ → Prop
  | .term env a k => termRun instr faults t env a (termFrame instr faults t k)
  | .value v k => termFrame instr faults t k v
  | .region env r k => regionRun instr faults t env r k
  | .branch i v k => regionFrame instr faults t k i v
  | .request f a k => termFrame instr faults t (.op f k) a

variable {instr faults t} {c d : Control α Φ} {s m : σ}

private theorem admin_back (h : Admin c d) (rest : pending instr faults t d s) :
    pending instr faults t c s := by
  cases h with
  | var => exact .inr ⟨_, _, .var, rest⟩
  | unit => exact .inr ⟨_, _, .unit, rest⟩
  | op =>
    rcases rest with h | ⟨_, _, arg, call | ⟨_, _, call, next⟩⟩
    · exact .inl (.op_arg h)
    · exact .inl (.op_fault arg call)
    · exact .inr ⟨_, _, .op arg call, next⟩
  | let₁ =>
    rcases rest with h | ⟨_, _, arg, h | ⟨_, _, body, next⟩⟩
    · exact .inl (.let₁_arg h)
    · exact .inl (.let₁_body arg h)
    · exact .inr ⟨_, _, .let₁ arg body, next⟩
  | pair =>
    rcases rest with h | ⟨_, _, arg, h | ⟨_, _, right, next⟩⟩
    · exact .inl (.pair_left h)
    · exact .inl (.pair_right arg h)
    · exact .inr ⟨_, _, .pair arg right, next⟩
  | let₂ =>
    rcases rest with h | ⟨_, _, arg, _, _, rfl, h | ⟨_, _, body, next⟩⟩
    · exact .inl (.let₂_arg h)
    · exact .inl (.let₂_body arg h)
    · exact .inr ⟨_, _, .let₂ arg body, next⟩
  | inl =>
    rcases rest with h | ⟨_, _, arg, next⟩
    · exact .inl (.inl h)
    · exact .inr ⟨_, _, .inl arg, next⟩
  | inr =>
    rcases rest with h | ⟨_, _, arg, next⟩
    · exact .inl (.inr h)
    · exact .inr ⟨_, _, .inr arg, next⟩
  | case =>
    rcases rest with h | ⟨_, _, arg, ⟨_, rfl, tail⟩ | ⟨_, rfl, tail⟩⟩
    · exact .inl (.case_arg h)
    · rcases tail with h | ⟨_, _, body, next⟩
      · exact .inl (.case_inl arg h)
      · exact .inr ⟨_, _, .case_inl arg body, next⟩
    · rcases tail with h | ⟨_, _, body, next⟩
      · exact .inl (.case_inr arg h)
      · exact .inr ⟨_, _, .case_inr arg body, next⟩
  | abort =>
    rcases rest with h | ⟨_, _, _, impossible⟩
    · exact .inl (.abort_arg h)
    · exact impossible.elim
  | regionBr =>
    rcases rest with h | ⟨_, _, arg, next⟩
    · exact .inl (.br h)
    · exact .inr ⟨_, _, _, .br arg, next⟩
  | regionLet₁ =>
    rcases rest with h | ⟨_, _, arg, h | ⟨_, _, _, body, next⟩⟩
    · exact .inl (.let₁_arg h)
    · exact .inl (.let₁_body arg h)
    · exact .inr ⟨_, _, _, .let₁ arg body, next⟩
  | regionLet₂ =>
    rcases rest with h | ⟨_, _, arg, _, _, rfl, h | ⟨_, _, _, body, next⟩⟩
    · exact .inl (.let₂_arg h)
    · exact .inl (.let₂_body arg h)
    · exact .inr ⟨_, _, _, .let₂ arg body, next⟩
  | regionCase =>
    rcases rest with h | ⟨_, _, arg, ⟨_, rfl, tail⟩ | ⟨_, rfl, tail⟩⟩
    · exact .inl (.case_arg h)
    · rcases tail with h | ⟨_, _, _, body, next⟩
      · exact .inl (.case_inl arg h)
      · exact .inr ⟨_, _, _, .case_inl arg body, next⟩
    · rcases tail with h | ⟨_, _, _, body, next⟩
      · exact .inl (.case_inr arg h)
      · exact .inr ⟨_, _, _, .case_inr arg body, next⟩
  | cfg =>
    rcases rest with h | ⟨_, _, _, arg, h | ⟨_, _, _, follow, next⟩⟩
    · exact .inl (.cfg_entry h)
    · exact .inl (.cfg_follow arg h)
    · exact .inr ⟨_, _, _, .cfg arg follow, next⟩
  | follow hi =>
    rcases rest with h | ⟨_, _, _, arg, h | ⟨_, _, _, follow, next⟩⟩
    · exact .inl (.body hi h)
    · exact .inl (.step hi arg h)
    · exact .inr ⟨_, _, _, .step hi arg follow, next⟩
  | exit hi => exact .inr ⟨_, _, _, .exit hi, rest⟩
  | bind₂ | regionBind₂ => exact ⟨_, _, rfl, rest⟩
  | caseLeft | regionLeft => exact .inl ⟨_, rfl, rest⟩
  | caseRight | regionRight => exact .inr ⟨_, rfl, rest⟩
  | request | bind₁ | pairLeft | pairRight | injectLeft | injectRight | branch | regionBind₁ =>
    exact rest

private theorem run_back (h : Run instr c s d m) : pending instr faults t d m → pending instr faults t c s := by
  induction h with
  | refl => exact id
  | head step _ ih =>
    intro rest
    cases step with
    | admin h => exact admin_back h (ih rest)
    | instruction call => exact .inr ⟨_, _, call, ih rest⟩

theorem request_fault {env : Env α} {r : LambdaSSA.Region Φ} {f : Φ} {a : Value α}
    (h : Requests instr env r s f a m) (fail : faults f a m t) :
    Region.Fault instr faults env r s t := by
  obtain ⟨k, run⟩ := h
  rcases run_back (faults := faults) (t := t) run (.inl fail) with stop | ⟨_, _, _, _, impossible⟩
  · exact stop
  · exact impossible.elim

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Faults
