module

public import Silmaril.Proofs.Calculi.Forth.Control.Scopes

/-! # Dictionary recursion implements finite paths through a block table -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Control.Proofs

open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA (Region)
open Silmaril.Isotope.LambdaSSA.Semantics (Env)
open Silmaril.Isotope.LambdaSSA.Semantics.Region (Follow)
local notation "Eval" => Isotope.LambdaSSA.Semantics.Region.Eval

variable {α Φ W : Type} {rel : Spec α Φ W} {input : Env α} {instr : Instr α Φ W}
  {n k l : Nat} {bs : Fin n → Region Φ} {vs : List (Value α)} {xs : List (Cell α)}
  {x y : Value α} {s t : W} {P : Post α W} {out : Store α W}

def tag (z : Nat × Value α) : Cell α := .jump z.1 z.2

def Correct (rel : Spec α Φ W) (input : Env α) (instr : Instr α Φ W) (r : Region Φ) :=
  Framed rel (region r) tag (fun vs s z t => Eval instr (context input vs) r s z.1 z.2 t)

private theorem unroll {p : Program α Φ} {st : Store α W} :
    Run rel [.call (.loop n p)] st out ↔
      Run rel (op (.localExit n) ++ choose (p ++ [.call (.loop n p)]) []) st out := by
  constructor
  · rintro ⟨_, h⟩; obtain ⟨j, run, _⟩ := (call_cost rfl).mp h; exact ⟨j, run⟩
  · rintro ⟨j, h⟩; exact ⟨_, (call_cost rfl).mpr ⟨j, h, rfl⟩⟩

private theorem shorter (H : Exact rel input instr) {p : Program α Φ} {fuel : Nat}
    (inside : k < n)
    (h : Effects.Succeeds rules rel fuel [.call (.loop n p)] ⟨.jump k x :: xs, s⟩ out) :
    ∃ mid i, i < fuel ∧ Run rel p ⟨.jump k x :: xs, s⟩ mid ∧
      Effects.Succeeds rules rel i [.call (.loop n p)] mid out := by
  obtain ⟨j, body, cost₁⟩ := (call_cost (x := .loop n p) rfl).mp h
  obtain ⟨b, u, test, rest, cost₂⟩ := Effects.succeeds_prim_iff.mp body
  have yes : u = ⟨.flag true :: .jump k x :: xs, s⟩ := by
    have eq := (H ..).mp test
    simpa [spec, structural, Stack.apply, inside] using eq.symm
  subst u
  obtain ⟨d, next, cost₃⟩ := choose_cost.mp rest
  obtain ⟨a, i, v, block, more, cost₄⟩ := Effects.succeeds_append_iff.mp next
  exact ⟨v, i, by omega, ⟨a, block⟩, more⟩

variable (H : Exact rel input instr)
include H

theorem routed (hb : ∀ i, Correct rel input instr (bs i)) (i : Fin n) :
    May rel (route (fun j => region (bs j))) (.jump i.val x :: .frame vs :: xs) s P ↔
      ∃ z t, Eval instr (context input (x :: vs)) (bs i) s z.1 z.2 t ∧ P (tag z :: .frame vs :: xs) t := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, route, seq, stack H, Stack.apply, Option.some.injEq,
        exists_eq_left', branch, ↓reduceIte]
      exact bind_one H (hb 0)
    | succ i =>
      simp only [Fin.val_succ, route, seq, stack H, Stack.apply, Option.some.injEq,
        exists_eq_left', branch, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun j => hb j.succ) i

private theorem loop_exit {p : Program α Φ} (outside : n ≤ k) :
    Run rel [.call (.loop n p)] ⟨.jump k x :: xs, s⟩ out ↔
      out = ⟨.jump (k - n) x :: xs, s⟩ := by
  rw [unroll, run_iff, seq, stack H]
  simp only [Stack.apply, Nat.not_lt.mpr outside, ↓reduceIte, Option.some.injEq,
    exists_eq_left', run_choose, Bool.false_eq_true, ← run_iff, run_nil]

private theorem loop_step {p : Program α Φ} (inside : k < n) :
    Run rel [.call (.loop n p)] ⟨.jump k x :: xs, s⟩ out ↔
      ∃ mid, Run rel p ⟨.jump k x :: xs, s⟩ mid ∧ Run rel [.call (.loop n p)] mid out := by
  rw [unroll, run_iff, seq, stack H]
  simp only [Stack.apply, inside, ↓reduceIte, Option.some.injEq,
    exists_eq_left', run_choose, ← run_iff, run_append]

private theorem loop_sound {env : Env α} (h : Follow instr env bs k x s l y t)
    (hb : ∀ i, Correct rel input instr (bs i)) (agree : env = context input vs) :
    Run rel [.call (.loop n (route (fun i => region (bs i))))]
      ⟨.jump k x :: .frame vs :: xs, s⟩ ⟨.jump l y :: .frame vs :: xs, t⟩ := by
  induction h using Follow.rec (motive_1 := fun _ _ _ _ _ _ _ => True) with
  | br | let₁ | let₂ | case_inl | case_inr | cfg => trivial
  | exit outside => exact (loop_exit H outside).mpr rfl
  | step inside block _ _ ih =>
    refine (loop_step H inside).mpr ⟨_, ?_, ih hb agree⟩
    rw [agree] at block
    exact run_iff.mpr ((routed H hb ⟨_, inside⟩).mpr ⟨(_, _), _, block, rfl⟩)

/-- A smaller counted machine run warrants each recursive use of Follow. -/
private theorem loop_reflect (hb : ∀ i, Correct rel input instr (bs i)) {fuel : Nat}
    (h : Effects.Succeeds rules rel fuel [.call (.loop n (route (fun i => region (bs i))))]
      ⟨.jump k x :: .frame vs :: xs, s⟩ out) :
    ∃ z t, Follow instr (context input vs) bs k x s z.1 z.2 t ∧ out = ⟨tag z :: .frame vs :: xs, t⟩ := by
  induction fuel using Nat.strongRecOn generalizing k x s with
  | ind fuel ih =>
    by_cases inside : k < n
    · obtain ⟨_, i, lt, run, more⟩ := shorter H inside h
      obtain ⟨⟨l, y⟩, t, block, rfl⟩ := (routed H hb ⟨k, inside⟩).mp (run_iff.mp run)
      obtain ⟨z, u, follow, eq⟩ := ih i lt more
      exact ⟨z, u, .step inside block follow, eq⟩
    · have outside := Nat.le_of_not_gt inside
      exact ⟨(_, x), s, .exit outside, (loop_exit H outside).mp ⟨fuel, h⟩⟩

theorem loop_rule (hb : ∀ i, Correct rel input instr (bs i)) :
    May rel [.call (.loop n (route (fun i => region (bs i))))] (.jump k x :: .frame vs :: xs) s P ↔
      ∃ z t, Follow instr (context input vs) bs k x s z.1 z.2 t ∧ P (tag z :: .frame vs :: xs) t := by
  constructor
  · rintro ⟨_, _, ⟨_, h⟩, done⟩
    obtain ⟨z, t, follow, eq⟩ := loop_reflect H hb h
    obtain ⟨rfl, rfl⟩ := Effects.Store.mk.inj eq
    exact ⟨z, _, follow, done⟩
  · rintro ⟨⟨l, y⟩, t, follow, done⟩
    exact ⟨_, t, loop_sound H follow hb rfl, done⟩

end Silmaril.Calculi.Forth.Control.Proofs
