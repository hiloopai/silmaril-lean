module

public import Silmaril.Proofs.Calculi.ForspControlCategory.Words

/-! # The order of evaluation, destructors and atomic transitions -/

@[expose] public section
namespace Silmaril.Calculi.ForspControlCategory.Proofs

open ForspControl
open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA (Tm)
open Silmaril.Isotope.LambdaSSA.Semantics (Env extend)
open Silmaril.Isotope.LambdaSSA.Semantics.Tm (Eval)

variable {α Φ W X : Type} {rel : Spec α Φ W} {input env : Env α} {instr : Instr α Φ W}
  {A : Approx rel} {e : Bindings α Φ} {xs a b : Code α Φ} {s : W}
  {st : Store α Φ W} {d : Nat} {P Q : Effect α Φ W}

theorem Rule.effect (h : Rule A a st (atEnv e P)) (eq : ∀ ys t, P ys t ↔ Q ys t) :
    Rule A a st (atEnv e Q) := h.congr (fun _ => and_congr_right fun _ => eq _ _)

def yields (enc : X → Value α) (xs : Code α Φ) (R : X → W → Prop) : Effect α Φ W :=
  fun ys t => ∃ x, R x t ∧ ys = box (enc x) :: xs

theorem Rule.chain {R : X → W → Prop} {enc : X → Value α} {next : X → W → Effect α Φ W}
    (h : Rule A a st (atEnv e (yields enc xs R)))
    (k : ∀ x t, Rule A b ⟨e, box (enc x) :: xs, t⟩ (atEnv e (next x t))) :
    Rule A (a ++ b) st (atEnv e (fun ys u => ∃ x t, R x t ∧ next x t ys u)) := by
  constructor
  · intro c out run
    rw [List.append_assoc] at run
    obtain ⟨⟨_, _, t⟩, ⟨rfl, x, hx, rfl⟩, rest⟩ := h.split run
    obtain ⟨z, ⟨he, hy⟩, rest⟩ := (k x t).split rest
    exact ⟨z, ⟨he, x, t, hx, hy⟩, rest⟩
  · rintro c z out ⟨he, x, t, hx, hy⟩ rest
    rw [List.append_assoc]
    exact h.join ⟨rfl, x, hx, rfl⟩ ((k x t).join ⟨he, hy⟩ rest)

variable (H : Exact rel input instr)
include H

private theorem invoke (lib : Library e) (f : Φ) (v : Value α) :
    Rule A [.data (.opcode f), callOp .invoke] ⟨e, box v :: xs, s⟩
      (atEnv e (yields id xs (instr f v s))) := by
  refine (literal _).seq (primitive H (lib.prim _) ?_ ?_)
  · rintro act y ⟨w, t, h, eq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .inl ⟨rfl, rfl, w, h, rfl⟩
  · rintro ⟨_, _, t⟩ ⟨rfl, w, h, rfl⟩
    exact ⟨w, t, h, rfl⟩

def unpack (K : Value α → Value α → Effect α Φ W) : Value α → Effect α Φ W
  | .pair x y => K x y
  | _ => never

theorem unpair (lib : Library e) (v : Value α) {K : Value α → Value α → Effect α Φ W}
    (k : ∀ x y, Rule A a ⟨put (put e (.var d) (box x)) (.var (d + 1)) (box y), xs, s⟩
      (atEnv (put (put e (.var d) (box x)) (.var (d + 1)) (box y)) (K x y))) :
    Rule A (bindTwo d a) ⟨e, box v :: xs, s⟩ (atEnv e (unpack K v)) := by
  cases v with
  | pair x y => exact bind₂ H lib x y (k x y)
  | atom | unit | inl | inr => exact bind₂_bad H lib _ (by simp)

def select (L R : Value α → Effect α Φ W) : Value α → Effect α Φ W
  | .inl x => L x
  | .inr x => R x
  | _ => never

theorem branches (ctx : Context input env d e) (v : Value α)
    {L R : Value α → Effect α Φ W}
    (l : ∀ {g} x, Context input (extend env x) (d + 1) g → Rule A a ⟨g, xs, s⟩ (atEnv g (L x)))
    (r : ∀ {g} x, Context input (extend env x) (d + 1) g → Rule A b ⟨g, xs, s⟩ (atEnv g (R x))) :
    Rule A (casesOnSum (bindOne d a) (bindOne d b)) ⟨e, box v :: xs, s⟩
      (atEnv e (select L R v)) := by
  cases v with
  | inl x =>
      exact cases_tag H ctx.lib true x
        (bind₁ H (ctx.test _).lib x (l x ((ctx.test _).bind x)))
  | inr x =>
      exact cases_tag H ctx.lib false x
        (bind₁ H (ctx.test _).lib x (r x ((ctx.test _).bind x)))
  | atom | unit | pair => exact cases_bad H ctx.lib _ (by simp) (by simp)

theorem term_rule (a : Tm Φ) (ctx : Context input env d e) (xs : Code α Φ) (s : W) :
    Rule A (term d a) ⟨e, xs, s⟩ (atEnv e (yields id xs (Eval instr env a s))) := by
  induction a generalizing env d e xs s with
  | var i =>
      refine (getVar H ctx i).at.effect ?_
      intro ys u
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨_, .var, rfl⟩
      · rintro ⟨_, h, rfl⟩; cases h; exact ⟨rfl, rfl⟩
  | unit =>
      refine (literal (.val .unit)).at.effect ?_
      intro ys u
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨_, .unit, rfl⟩
      · rintro ⟨_, h, rfl⟩; cases h; exact ⟨rfl, rfl⟩
  | op f _ ih =>
      refine ((ih ctx xs s).chain (fun x _ => invoke H ctx.lib f x)).effect ?_
      intro ys u
      constructor
      · rintro ⟨_, _, h, v, k, rfl⟩; exact ⟨v, .op h k, rfl⟩
      · rintro ⟨v, h, rfl⟩; cases h with | op h k => exact ⟨_, _, h, v, k, rfl⟩
  | let₁ _ _ ia ib =>
      refine ((ia ctx xs s).chain (fun x t => bind₁ H ctx.lib x (ib (ctx.bind x) xs t))).effect ?_
      intro ys u
      constructor
      · rintro ⟨_, _, h, v, k, rfl⟩; exact ⟨v, .let₁ h k, rfl⟩
      · rintro ⟨v, h, rfl⟩; cases h with | let₁ h k => exact ⟨_, _, h, v, k, rfl⟩
  | pair a b ia ib =>
      simp only [term, List.append_assoc]
      have pair (x y : Value α) (t : W) : To A [callOp .pair] ⟨e, box y :: box x :: xs, t⟩
          ⟨e, box (.pair x y) :: xs, t⟩ := op H (ctx.lib.prim _) (fun _ => Iff.rfl)
      refine ((ia ctx xs s).chain (fun x t => (ib ctx _ t).chain (fun y u => (pair x y u).at))).effect ?_
      intro ys u
      constructor
      · rintro ⟨_, _, h, _, _, k, rfl, rfl⟩; exact ⟨_, .pair h k, rfl⟩
      · rintro ⟨_, h, rfl⟩; cases h with | pair h k => exact ⟨_, _, h, _, _, k, rfl, rfl⟩
  | let₂ _ _ ia ib =>
      refine ((ia ctx xs s).chain (fun v t =>
        unpair H ctx.lib v (fun x y => ib ((ctx.bind x).bind y) xs t))).effect ?_
      intro ys u
      constructor
      · rintro ⟨v, _, h, k⟩
        cases v with
        | pair =>
            obtain ⟨w, k, rfl⟩ := k
            exact ⟨w, .let₂ h k, rfl⟩
        | atom | unit | inl | inr => exact k.elim
      · rintro ⟨w, h, rfl⟩; cases h with | let₂ h k => exact ⟨_, _, h, w, k, rfl⟩
  | inl _ ia =>
      have tag (x : Value α) (t : W) : To A [callOp .inl] ⟨e, box x :: xs, t⟩
          ⟨e, box (.inl x) :: xs, t⟩ := op H (ctx.lib.prim _) (fun _ => Iff.rfl)
      refine ((ia ctx xs s).chain (fun x t => (tag x t).at)).effect ?_
      intro ys u
      constructor
      · rintro ⟨_, _, h, rfl, rfl⟩; exact ⟨_, .inl h, rfl⟩
      · rintro ⟨_, h, rfl⟩; cases h with | inl h => exact ⟨_, _, h, rfl, rfl⟩
  | inr _ ia =>
      have tag (x : Value α) (t : W) : To A [callOp .inr] ⟨e, box x :: xs, t⟩
          ⟨e, box (.inr x) :: xs, t⟩ := op H (ctx.lib.prim _) (fun _ => Iff.rfl)
      refine ((ia ctx xs s).chain (fun x t => (tag x t).at)).effect ?_
      intro ys u
      constructor
      · rintro ⟨_, _, h, rfl, rfl⟩; exact ⟨_, .inr h, rfl⟩
      · rintro ⟨_, h, rfl⟩; cases h with | inr h => exact ⟨_, _, h, rfl, rfl⟩
  | case _ _ _ ia il ir =>
      refine ((ia ctx xs s).chain (fun v t =>
        branches H ctx v (fun _ c => il c xs t) (fun _ c => ir c xs t))).effect ?_
      intro ys u
      constructor
      · rintro ⟨v, _, h, k⟩
        cases v with
        | inl => obtain ⟨w, k, rfl⟩ := k; exact ⟨w, .case_inl h k, rfl⟩
        | inr => obtain ⟨w, k, rfl⟩ := k; exact ⟨w, .case_inr h k, rfl⟩
        | atom | unit | pair => exact k.elim
      · rintro ⟨w, h, rfl⟩
        cases h with
        | case_inl h k | case_inr h k => exact ⟨_, _, h, w, k, rfl⟩
  | abort _ ia =>
      refine ((ia ctx xs s).chain (fun _ _ => fails H (ctx.lib.prim .abort) (fun _ => Iff.rfl))).effect ?_
      intro ys u
      constructor
      · rintro ⟨_, _, _, bad⟩; exact bad.elim
      · rintro ⟨_, h, _⟩; cases h

end Silmaril.Calculi.ForspControlCategory.Proofs
