module

public import Silmaril.Calculi.Forth.Control.Denotation.Defs
public import Silmaril.Calculi.Forth.Denotation.Composition.Thms

/-! # Shared calling convention for expressions, jumps and blocks -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Control.Denotation.Proofs

open Elgot Isotope Isotope.LambdaSSA.Semantics
open Forth.Denotation (code code_append after)
open ITree.Interpret (bottom bottom_bind)

universe v
variable {α Φ W B : Type} {m : Type → Type v} [Monad m] [Iterate m]
variable (input : Env α) (instr : Erasure.Primitive (StateT W m) Φ α)

/-- The source sees the local bindings. Its result goes above the original
frame and an arbitrary suffix that may itself contain saved frames. -/
def Framed (body : Program α Φ) (cell : B → Cell α) (src : Env α → StateT W m B) : Prop :=
  ∀ vs xs w, code rules (minimal input instr) body ⟨.frame vs :: xs, w⟩ =
    ((src (context input vs)).run w >>= fun out =>
      pure (.ok ⟨cell out.1 :: .frame vs :: xs, out.2⟩))

variable [LawfulMonad m] [LawfulElgotMonad m]

private theorem afterNil : after (code rules (minimal input instr) []) = pure := by
  funext r
  cases r <;> simp [after]

theorem primitive (p : Prim Φ) (st : Store α W) :
    code rules (minimal input instr) [.prim p] st = minimal input instr p st := by
  rw [Forth.Denotation.code_prim, afterNil, bind_pure]

theorem stack (p : Stack) (xs : List (Cell α)) (w : W) :
    code rules (minimal input instr) (op p) ⟨xs, w⟩ =
      match p.apply input xs with
      | some ys => pure (.ok ⟨ys, w⟩)
      | none => bottom := by
  rw [op, primitive]
  rfl

theorem branch (l r : Program α Φ) (b : Bool) (xs : List (Cell α)) (w : W) :
    code rules (minimal input instr) (choose l r) ⟨.flag b :: xs, w⟩ =
      code rules (minimal input instr) (if b then l else r) ⟨xs, w⟩ := by
  rw [choose, Forth.Denotation.code_branch, afterNil]
  cases b <;> simp [Forth.Denotation.calls_unfold, rules]

/-- A valid tag selects one block, leaving its payload for the binding operation. -/
theorem routeScope {n : Nat} (bs : Fin n → Program α Φ) (i : Fin n)
    (x : Value α) (xs : List (Cell α)) (w : W) :
    code rules (minimal input instr) (route bs) ⟨.jump i.val x :: xs, w⟩ =
      code rules (minimal input instr) (scope .bind (bs i)) ⟨.val x :: xs, w⟩ := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [route, Fin.val_zero, code_append, stack, Stack.apply, pure_bind, after,
        branch, ↓reduceIte]
    | succ i =>
      simp only [route, Fin.val_succ, code_append, stack, Stack.apply, pure_bind, after,
        branch, Bool.false_eq_true, ↓reduceIte]
      exact ih _ i

variable {input instr} {a l r : Program α Φ} {cell : B → Cell α}
variable {src left right : Env α → StateT W m B}

theorem bindOne (h : Framed input instr a cell src)
    (x : Value α) (vs : List (Value α)) (xs : List (Cell α)) (w : W) :
    code rules (minimal input instr) (scope .bind a) ⟨.val x :: .frame vs :: xs, w⟩ =
      ((src (extend (context input vs) x)).run w >>= fun out =>
        pure (.ok ⟨cell out.1 :: .frame vs :: xs, out.2⟩)) := by
  unfold Framed at h
  simp only [scope, code_append, stack, Stack.apply, pure_bind, after, h, bind_assoc, context]

theorem bindPair (h : Framed input instr a cell src)
    (v : Value α) (vs : List (Value α)) (xs : List (Cell α)) (w : W) :
    code rules (minimal input instr) (scope .bindPair a) ⟨.val v :: .frame vs :: xs, w⟩ =
      ((match v with
        | .pair x y => src (extend (extend (context input vs) x) y)
        | _ => bad).run w >>= fun out => pure (.ok ⟨cell out.1 :: .frame vs :: xs, out.2⟩)) := by
  unfold Framed at h
  cases v <;> simp only [scope, code_append, stack, Stack.apply, pure_bind, after, h,
    bind_assoc, context, bad, StateT.run, bottom_bind]

theorem split (hl : Framed input instr l cell left) (hr : Framed input instr r cell right)
    (v : Value α) (vs : List (Value α)) (xs : List (Cell α)) (w : W) :
    code rules (minimal input instr) (scope .split (choose l r)) ⟨.val v :: .frame vs :: xs, w⟩ =
      ((match v with
        | .inl x => left (extend (context input vs) x)
        | .inr x => right (extend (context input vs) x)
        | _ => bad).run w >>= fun out => pure (.ok ⟨cell out.1 :: .frame vs :: xs, out.2⟩)) := by
  unfold Framed at hl hr
  cases v <;> simp only [scope, code_append, stack, Stack.apply, pure_bind, after, branch,
    Bool.false_eq_true, ↓reduceIte, hl, hr, bind_assoc, context, bad, StateT.run, bottom_bind]

/-- The body can consume an entry argument between the fresh frame and the
suffix. Removing the frame leaves only the result and the suffix. -/
theorem opening {xs ys : List (Cell α)} {w : W} {act : StateT W m B}
    (h : code rules (minimal input instr) a ⟨.frame [] :: xs, w⟩ =
      (act.run w >>= fun out => pure (.ok ⟨cell out.1 :: .frame [] :: ys, out.2⟩))) :
    code rules (minimal input instr) (openCode a) ⟨xs, w⟩ =
      (act.run w >>= fun out => pure (.ok ⟨cell out.1 :: ys, out.2⟩)) := by
  simp only [openCode, List.singleton_append, Forth.Denotation.code_lit,
    code_append, h, bind_assoc, pure_bind, after, stack, Stack.apply]

theorem taking {x : Cell α} {xs : List (Cell α)} {w : W} {act : StateT W m B}
    (h : code rules (minimal input instr) a ⟨x :: .frame [] :: xs, w⟩ =
      (act.run w >>= fun out => pure (.ok ⟨cell out.1 :: .frame [] :: xs, out.2⟩))) :
    code rules (minimal input instr) (openCode (op .swap ++ a)) ⟨x :: xs, w⟩ =
      (act.run w >>= fun out => pure (.ok ⟨cell out.1 :: xs, out.2⟩)) := by
  apply opening
  simp only [code_append, stack, Stack.apply, pure_bind, after, h]

end Silmaril.Calculi.Forth.Control.Denotation.Proofs
