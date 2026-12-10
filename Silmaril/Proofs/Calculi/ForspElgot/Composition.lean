module

public import Silmaril.Proofs.Calculi.ForspElgot.Transition
public import Silmaril.Calculi.ForspTyped.Partial.Defs

/-! # Lexical calls and composition at instruction boundaries -/

public section
namespace Silmaril.Calculi.ForspElgot.Proofs

open Forsp Elgot
open ForspTyped.Partial (Boundary)

universe u

variable {S D P E K W : Type} {m : Type → Type u}
variable [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]
variable [DecidableEq S] [EnvOps S (Obj S D P) E] [StackOps (Obj S D P) K]
variable (rules : Rules S W) (h : HandlerM m S D P E K W)

theorem denoteConfig_save (c : Config S D P E K W) (rest : Obj S D P) (env : E)
    (k : List (Obj S D P × E)) :
    denoteConfig rules h (c.save ((rest, env) :: k)) =
      denoteConfig rules h c >>=
        after (fun st => denoteConfig rules h ⟨.code rest, { st with env }, k⟩) := by
  let i (x : Config S D P E K W) := x.save ((rest, env) :: k)
  let exit : Outcome S E K W → Outcome S E K W ⊕ Config S D P E K W
    | .error e => .inl (.error e)
    | .ok st => .inr ⟨.code rest, { st with env }, k⟩
  have square (x : Config S D P E K W) :
      body rules h (i x) = body rules h x >>= pure ∘ Sum.elim exit (Sum.inr ∘ i) := by
    simp only [body, i, stepM_save, bind_assoc, pure_bind, Function.comp_apply]
    apply bind_congr
    intro r
    cases r <;> rfl
  refine (iter_transfer _ _ _ _ square c).trans ?_
  apply bind_congr
  intro r
  cases r <;> rfl

private theorem call (b : Obj S D P) (st : Store E K W) (env : E) :
    denoteConfig rules h ⟨.code b, st, [(.nil, env)]⟩ =
      code rules h b st >>= pure ∘ restore env := by
  refine (denoteConfig_save rules h ⟨.code b, st, []⟩ .nil env []).trans ?_
  apply bind_congr
  intro r
  cases r with
  | ok s => exact code_nil rules h { s with env }
  | error _ => rfl

theorem applyValue_closure (b : Obj S D P) (env : Env S D P) (i : Nat) (st : Store E K W) :
    applyValue rules h (.closure b env i) st =
      code rules h b { st with env := EnvOps.load env } >>= pure ∘ restore st.env := by
  rw [applyValue, force_closure, call]

theorem applyValue_prim (p : P) (st : Store E K W) :
    applyValue rules h (.prim p) st = h p st >>= respond rules h := by
  rw [applyValue, force_prim]
  apply bind_congr
  rintro ⟨act, out⟩
  cases act with
  | next => exact code_nil rules h out
  | compute b => exact call rules h b out out.env
  | force _ | fail _ => rfl

theorem code_append {xs : List (Obj S D P)} (hx : Boundary rules.quote xs)
    (ys : List (Obj S D P)) (st : Store E K W) :
    code rules h (.list (xs ++ ys)) st =
      code rules h (.list xs) st >>= after (code rules h (.list ys)) := by
  induction hx generalizing st with
  | nil => simp [Obj.list, code_nil, after]
  | @quote datum xs _ ih =>
    change code rules h (.pair (.sym rules.quote) (.pair datum (.list (xs ++ ys)))) st =
      code rules h (.pair (.sym rules.quote) (.pair datum (.list xs))) st >>= _
    rw [code_quote, code_quote, ih]
  | @word v xs hv _ ih =>
    change code rules h (.pair v (.list (xs ++ ys))) st =
      code rules h (.pair v (.list xs)) st >>= _
    rw [code_word _ _ _ hv, code_word rules h v hv (.list xs), bind_assoc]
    apply bind_congr
    intro r
    cases r <;> simp [after, ih]

private theorem observe_append {A : Type}
    (observe : Outcome S E K W → Except (Fault S) A × Store E K W)
    (fault : ∀ e st, observe (.error (e, st)) = (.error e, st))
    {xs : List (Obj S D P)} (hx : Boundary rules.quote xs) (ys : List (Obj S D P)) :
    (ExceptT.mk (fun st => code rules h (.list (xs ++ ys)) st >>= pure ∘ observe) :
      EvalM S E K W m A) =
      denote rules h (.list xs) >>= fun _ =>
        ExceptT.mk (fun st => code rules h (.list ys) st >>= pure ∘ observe) := by
  apply ExceptT.ext
  apply StateT.ext
  intro st
  rw [ExceptT.run_bind, StateT.run_bind]
  simp only [denote, ExceptT.run_mk, StateT.run,
    code_append rules h hx, bind_assoc, Function.comp_apply, pure_bind]
  apply bind_congr
  rintro (⟨e, s⟩ | s)
  · simp [commandResult, after, fault]
    rfl
  · rfl

theorem denote_append {xs : List (Obj S D P)} (hx : Boundary rules.quote xs)
    (ys : List (Obj S D P)) :
    denote rules h (.list (xs ++ ys)) =
      denote rules h (.list xs) >>= fun _ => denote rules h (.list ys) :=
  observe_append rules h commandResult (fun _ _ => rfl) hx ys

theorem denoteValue_append {xs : List (Obj S D P)} (hx : Boundary rules.quote xs)
    (ys : List (Obj S D P)) :
    denoteValue rules h (.list (xs ++ ys)) =
      denote rules h (.list xs) >>= fun _ => denoteValue rules h (.list ys) :=
  observe_append rules h valueResult (fun _ _ => rfl) hx ys

end Silmaril.Calculi.ForspElgot.Proofs
