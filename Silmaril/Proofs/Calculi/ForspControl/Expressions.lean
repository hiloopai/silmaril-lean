module

public import Silmaril.Proofs.Calculi.ForspControl.Bindings

public section
namespace Silmaril.Calculi.ForspControl.Proofs

open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA.Semantics (Env)
open Silmaril.Isotope.LambdaSSA.Semantics.Tm (Eval)

variable {α Φ W : Type} {rel : Spec α Φ W} {input env : Env α} {instr : Instr α Φ W}
  {e : Bindings α Φ} {xs : Code α Φ} {s t : W} {d : Nat}

theorem handler_supports (op : Op α Φ W) :
    Supports (Forsp.graph (handler input op)) input (fun f a s b t => op f a s = some (b, t)) := by
  intro p st reply hr
  unfold spec at hr
  unfold Forsp.graph handler
  split at hr
  · obtain ⟨b, w, app, rfl⟩ := hr
    simp_all
  · exact hr

theorem invoke (H : Supports rel input instr) (i : Installed e)
    {f : Φ} {v w : Value α} (h : instr f v s w t) :
    Prefix rel [.data (.opcode f), callOp .invoke] e (box v :: xs) s e (box w :: xs) t :=
  (data _).seq (op H (i.prim .invoke) ⟨w, t, h, rfl⟩)

theorem expr_prefix (H : Supports rel input instr) {a : Expr α Φ}
    {v : Value α} (h : Expr.Eval instr env a s v t) (c : Context input env d e) (xs : Code α Φ) :
    Prefix rel (expr d a) e xs s e (box v :: xs) t := by
  induction h generalizing d e xs with
  | var => exact getVar H c _
  | lit => exact data _
  | op _ h ih => exact (ih c xs).seq (invoke H c.lib h)
  | bind _ _ ia ib => exact (ia c xs).seq (bind₁ H c.lib (ib (c.bind _) xs))
  | @ite _ _ _ _ _ middle _ _ q _ _ test branch =>
      refine choose_eval (e' := e) (e'' := e) (q := q) (t := middle) H c.lib ?_ ?_
      · intro tail
        exact (test c tail).seq (op H (c.lib.prim .isLeft) (by cases q <;> rfl))
      · cases q <;> exact branch c xs

theorem term_prefix (H : Supports rel input instr) {a : Silmaril.Isotope.LambdaSSA.Tm Φ}
    {v : Value α} (h : Eval instr env a s v t) (c : Context input env d e) (xs : Code α Φ) :
    Prefix rel (term d a) e xs s e (box v :: xs) t := by
  induction h generalizing d e xs with
  | var => exact getVar H c _
  | unit => exact data _
  | op _ h ih => exact (ih c xs).seq (invoke H c.lib h)
  | pair _ _ il ir => exact ((il c xs).seq (ir c _)).seq (op H (c.lib.prim .pair) rfl)
  | let₁ _ _ ia ib => exact (ia c xs).seq (bind₁ H c.lib (ib (c.bind _) xs))
  | let₂ _ _ ia ib => exact (ia c xs).seq (bind₂ H c.lib (ib ((c.bind _).bind _) xs))
  | inl _ ih => exact (ih c xs).seq (op H (c.lib.prim .inl) rfl)
  | inr _ ih => exact (ih c xs).seq (op H (c.lib.prim .inr) rfl)
  | case_inl _ _ ia ib =>
      refine (ia c xs).seq (cases_eval H c.lib true ?_)
      exact bind₁ H (c.test _).lib (ib ((c.test _).bind _) xs)
  | case_inr _ _ ia ib =>
      refine (ia c xs).seq (cases_eval H c.lib false ?_)
      exact bind₁ H (c.test _).lib (ib ((c.test _).bind _) xs)

end Silmaril.Calculi.ForspControl.Proofs
