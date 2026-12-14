module

public import Silmaril.Calculi.Forth.Control.Defs
public import Silmaril.Calculi.Forth.Effects.Success.Thms

/-! # Composition of finite successful Forth observations -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Control.Proofs

open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA.Semantics (Env)

variable {α Φ W : Type}

abbrev Run (rel : Spec α Φ W) (p : Program α Φ) (st out : Store α W) :=
  ∃ n, Effects.Succeeds rules rel n p st out

abbrev Post (α W : Type) := List (Cell α) → W → Prop

/-- May reach a store satisfying the continuation. -/
def May (rel : Spec α Φ W) (p : Program α Φ) (xs : List (Cell α)) (s : W) (P : Post α W) :=
  ∃ ys t, Run rel p ⟨xs, s⟩ ⟨ys, t⟩ ∧ P ys t

variable {rel : Spec α Φ W} {input : Env α} {instr : Instr α Φ W}
  {p q : Program α Φ} {xs : List (Cell α)} {s : W} {P : Post α W} {st out : Store α W}

theorem run_nil : Run rel [] st out ↔ out = st := by
  simp [Run, Effects.succeeds_nil_iff]

theorem run_lit {x : Cell α} : Run rel [.lit x] ⟨xs, s⟩ out ↔ out = ⟨x :: xs, s⟩ := by
  simp [Run, Effects.succeeds_lit_iff, Effects.succeeds_nil_iff, and_assoc]

theorem run_prim {a : Prim Φ} : Run rel [.prim a] st out ↔ rel a st (.ok out) := by
  simp [Run, Effects.succeeds_prim_iff, Effects.succeeds_nil_iff, ← and_assoc]
  simp [and_assoc, exists_and_left]

theorem run_append : Run rel (p ++ q) st out ↔ ∃ mid, Run rel p st mid ∧ Run rel q mid out := by
  constructor
  · rintro ⟨n, h⟩
    obtain ⟨i, j, u, a, b, _⟩ := Effects.succeeds_append_iff.mp h
    exact ⟨u, ⟨i, a⟩, j, b⟩
  · rintro ⟨u, ⟨i, a⟩, j, b⟩
    exact ⟨i + j - 1, Effects.succeeds_append_iff.mpr ⟨i, j, u, a, b, by have := a.pos; omega⟩⟩

theorem call_cost {x : Name α Φ} {n : Nat} (dict : rules.dict x = some p) :
    Effects.Succeeds rules rel n [.call x] st out ↔
      ∃ i, Effects.Succeeds rules rel i p st out ∧ n = 1 + i + 1 := by
  rw [Effects.succeeds_call_iff, dict]
  simp [Effects.succeeds_nil_iff, ← and_assoc]
  simp [and_assoc, exists_and_left]

theorem choose_cost {b : Bool} {n : Nat} :
    Effects.Succeeds rules rel n (choose p q) ⟨.flag b :: xs, s⟩ out ↔
      ∃ i, Effects.Succeeds rules rel i (if b then p else q) ⟨xs, s⟩ out ∧ n = 3 + i + 1 := by
  unfold choose
  rw [Effects.succeeds_branch_body_iff]
  cases b <;> simp [Effects.succeeds_nil_iff, rules, and_assoc, exists_and_left] <;>
    simp [← and_assoc, exists_and_right] <;> simp [and_assoc, exists_and_left]

theorem run_choose {b : Bool} :
    Run rel (choose p q) ⟨.flag b :: xs, s⟩ out ↔ Run rel (if b then p else q) ⟨xs, s⟩ out := by
  constructor
  · rintro ⟨_, h⟩; obtain ⟨i, k, _⟩ := choose_cost.mp h; exact ⟨i, k⟩
  · rintro ⟨i, h⟩; exact ⟨_, choose_cost.mpr ⟨i, h, rfl⟩⟩

theorem run_iff : Run rel p ⟨xs, s⟩ out ↔ May rel p xs s (fun ys t => out = ⟨ys, t⟩) :=
  ⟨fun h => ⟨out.stack, out.world, h, rfl⟩, fun ⟨_, _, h, eq⟩ => eq.symm ▸ h⟩

theorem handler_exact (f : Op α Φ W) :
    Exact (Effects.graph (handler input f)) input (fun op a s b t => f op a s = some (b, t)) := by
  rintro (p | op) ⟨xs, s⟩ out
  · rfl
  cases xs with
  | nil => simp [Effects.graph, handler, spec]
  | cons c xs =>
    cases c with
    | flag | frame | jump => simp [Effects.graph, handler, spec]
    | val a =>
      cases h : f op a s with
      | none => simp [Effects.graph, handler, spec, h]
      | some pair =>
        obtain ⟨b, t⟩ := pair
        simp [Effects.graph, handler, spec, h, and_assoc, exists_and_left, Effects.Reply.ok.injEq, eq_comm]
        exact ⟨Effects.Reply.ok.inj, congrArg Effects.Reply.ok⟩

theorem seq :
    May rel (p ++ q) xs s P ↔ May rel p xs s (fun ys t => May rel q ys t P) := by
  unfold May
  constructor
  · rintro ⟨zs, u, run, done⟩
    obtain ⟨⟨ys, t⟩, hp, hq⟩ := run_append.mp run
    exact ⟨ys, t, hp, zs, u, hq, done⟩
  · rintro ⟨ys, t, hp, zs, u, hq, done⟩
    exact ⟨zs, u, run_append.mpr ⟨_, hp, hq⟩, done⟩

theorem literal {c : Cell α} : May rel [.lit c] xs s P ↔ P (c :: xs) s := by
  simp [May, run_lit, and_assoc, exists_and_left]

theorem branch {b : Bool} :
    May rel (choose p q) (.flag b :: xs) s P ↔ May rel (if b then p else q) xs s P := by
  simp only [May, run_choose]

variable (H : Exact rel input instr)
include H

theorem stack {a : Stack} :
    May rel (op a) xs s P ↔ ∃ ys, a.apply input xs = some ys ∧ P ys s := by
  unfold Exact at H
  simp only [May, op, run_prim, H, spec, structural]
  cases a.apply input xs <;> simp [and_assoc, exists_and_left]

theorem invoke {f : Φ} {x : Value α} :
    May rel [.prim (.invoke f)] (.val x :: xs) s P ↔
      ∃ y t, instr f x s y t ∧ P (.val y :: xs) t := by
  unfold Exact at H
  simp only [May, run_prim, H, spec, Effects.Reply.ok.injEq, Effects.Store.mk.injEq]
  constructor
  · rintro ⟨_, _, ⟨y, t, h, rfl, rfl⟩, done⟩
    exact ⟨y, _, h, done⟩
  · rintro ⟨y, t, h, done⟩
    exact ⟨_, _, ⟨y, t, h, rfl, rfl⟩, done⟩

end Silmaril.Calculi.Forth.Control.Proofs
