module

public import Silmaril.Proofs.Calculi.ForspControl.Expressions

public section
namespace Silmaril.Calculi.ForspControl.Proofs

open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA (Region)
open Silmaril.Isotope.LambdaSSA.Semantics (Env)
open Silmaril.Isotope.LambdaSSA.Semantics.Region (Eval)
open Forsp (lookup)

variable {α Φ W : Type} {rel : Spec α Φ W} {input env : Env α} {instr : Instr α Φ W}
  {e e' : Bindings α Φ} {xs ys : Code α Φ} {s t : W} {d k n : Nat} {v : Value α}
  (H : Supports rel input instr)
include H

private theorem wrap (lib : Installed e) (k : Nat) :
    Prefix rel (List.replicate k (callOp .inr)) e (box (.inl v) :: xs) s e
      (box (transfer k v) :: xs) s := by
  induction k with
  | zero => exact Prefix.nil
  | succ k ih =>
      rw [List.replicate_succ']
      exact ih.seq (op H (lib.prim .inr) rfl)

/-- Running out of handlers consumes exactly the local label prefix. -/
private theorem miss (bs : Fin n → Code α Φ) (lib : Installed e) (h : n ≤ k) :
    Prefix rel (dispatch n bs) e (box (transfer k v) :: xs) s e
      (box (transfer (k - n) v) :: xs) s := by
  induction n generalizing k e with
  | zero => exact Prefix.nil
  | succ n ih =>
      cases k with
      | zero => omega
      | succ k =>
          rw [Nat.succ_sub_succ_eq_sub]
          exact cases_eval H lib false (ih _ (lib.put _ _) (Nat.le_of_succ_le_succ h))

/-- Tests can shadow only the scratch name. In particular, the captured
source context and the self reference are available in the selected arm. -/
private theorem hit (bs : Fin n → Code α Φ) (ctx : Context input env d e)
    {self : Object α Φ} (hs : lookup (.slot .self) e = some self) (h : k < n)
    (run : ∀ {f}, Context input env d f → lookup (.slot .self) f = some self →
      Prefix rel (bs ⟨k, h⟩ ++ recur) f (box v :: xs) s f ys t) :
    Prefix rel (dispatch n bs) e (box (transfer k v) :: xs) s e ys t := by
  induction n generalizing k e with
  | zero => omega
  | succ n ih =>
      cases k with
      | zero =>
          refine cases_eval H ctx.lib true ?_
          exact run (ctx.test _) hs
      | succ k =>
          refine cases_eval H ctx.lib false ?_
          exact ih (fun i => bs i.succ) (ctx.test _) hs (Nat.lt_of_succ_lt_succ h) run

private theorem again (lib : Installed e) {body : Code α Φ} {capture : Bindings α Φ}
    (hs : lookup (.slot .self) e = some (clos body capture))
    (run : Prefix rel body capture (clos body capture :: xs) s e' ys t) :
    Prefix rel recur e xs s e ys t :=
  (fetch H (lib.prim .push) hs).seq (call (by decide) hs run)

private theorem enter (lib : Installed e) {bs : Fin n → Code α Φ}
    (run : Prefix rel (driver n bs) e (clos (driver n bs) e :: xs) s e' ys t) :
    Prefix rel (loop n bs) e xs s e ys t :=
  runScope H lib (((thunk _).seq (save H (lib.prim .pop) .self _)).seq
    (again H (lib.put .self _) rfl run))

/-- Induction over the mutually defined native region and transfer rules.
The second motive runs the very same driver at each internal jump. -/
theorem region_prefix {r : Region Φ} (h : Eval instr env r s k v t)
    (ctx : Context input env d e) (xs : Code α Φ) :
    Prefix rel (region d r) e xs s e (box (transfer k v) :: xs) t := by
  induction h using Eval.rec
      (motive_2 := fun env {n} bs k a s label v t _ =>
        ∀ {d e}, Context input env d e → ∀ xs,
          let body := driver n (fun i => bindOne d (region (d + 1) (bs i)))
          let self := clos body e
          Prefix rel body e (self :: box (transfer k a) :: xs) s
            (put e .self self) (box (transfer label v) :: xs) t)
      generalizing d e xs with
  | br h =>
      exact ((term_prefix H h ctx xs).seq (op H (ctx.lib.prim .inl) rfl)).seq (wrap H ctx.lib _)
  | let₁ h _ ih =>
      exact (term_prefix H h ctx xs).seq (bind₁ H ctx.lib (ih (ctx.bind _) xs))
  | let₂ h _ ih =>
      exact (term_prefix H h ctx xs).seq (bind₂ H ctx.lib (ih ((ctx.bind _).bind _) xs))
  | case_inl h _ ih =>
      refine (term_prefix H h ctx xs).seq (cases_eval H ctx.lib true ?_)
      exact bind₁ H (ctx.test _).lib (ih ((ctx.test _).bind _) xs)
  | case_inr h _ ih =>
      refine (term_prefix H h ctx xs).seq (cases_eval H ctx.lib false ?_)
      exact bind₁ H (ctx.test _).lib (ih ((ctx.test _).bind _) xs)
  | cfg _ _ entry follow => exact (entry ctx xs).seq (enter H ctx.lib (follow ctx xs))
  | exit outside =>
      rename_i d e ctx xs body self
      exact (save H (ctx.lib.prim .pop) .self _).seq (miss H _ (ctx.lib.put _ _) outside)
  | step inside _ _ block follow =>
      rename_i d e ctx xs body self
      refine (save H (ctx.lib.prim .pop) .self _).seq (hit H _ (ctx.self _) rfl inside ?_)
      intro f cf hs
      exact (bind₁ H cf.lib (block (cf.bind _) xs)).seq (again H cf.lib hs (follow ctx xs))

end Silmaril.Calculi.ForspControl.Proofs
