module

public import Silmaril.Calculi.ForspElgot.Defs

/-! # The one-step interface to Forsp dispatch -/

public section
namespace Silmaril.Calculi.ForspElgot.Proofs

open Forsp Elgot

variable {S D P E K W : Type} {m n : Type → Type}
variable [Monad m] [DecidableEq S] [EnvOps S (Obj S D P) E] [StackOps (Obj S D P) K]
variable (rules : Rules S W) (h : HandlerM m S D P E K W)

theorem map_body [Iterate m] [Monad n] [Iterate n] (φ : IterHom m n) (c : Config S D P E K W) :
    φ.map (body rules h c) = body rules (φ.handler h) c := by
  unfold body stepM
  cases dispatch rules c <;> simp [φ.map_bind, φ.map_pure, IterHom.handler, Function.comp_def]

variable [LawfulMonad m]

theorem stepM_save (c : Config S D P E K W) (k : List (Obj S D P × E)) :
    stepM rules h (c.save k) = stepM rules h c >>= fun r => pure (r.save k) := by
  rcases c with ⟨ctrl, st, frames⟩
  cases ctrl with
  | code b =>
    cases b with
    | nil => cases frames <;> cases k <;> simp [stepM, dispatch, Config.save, Result.save]
    | pair cmd rest i =>
      cases cmd with
      | sym x =>
        by_cases hx : x = rules.quote
        · cases rest <;> simp [stepM, dispatch, hx, Config.save, Result.save]
        · cases hv : EnvOps.lookup x st.env <;> simp [stepM, dispatch, hx, hv, Config.save, Result.save]
      | _ => simp [stepM, dispatch, Config.save, Result.save]
    | _ => simp [stepM, dispatch, Config.save, Result.save]
  | force v rest =>
    cases v with
    | prim p =>
      simp only [stepM, dispatch, Config.save, bind_assoc, pure_bind]
      apply bind_congr
      rintro ⟨act, st'⟩
      cases act <;> rfl
    | _ => simp [stepM, dispatch, Config.save, Result.save]

theorem body_nil (st : Store E K W) :
    body rules h ⟨.code .nil, st, []⟩ = pure (.inl (.ok st)) := by
  simp [body, stepM, dispatch, classify]

theorem body_quote (v rest : Obj S D P) (i j : Nat) (st : Store E K W) :
    body rules h ⟨.code (.pair (.sym rules.quote) (.pair v rest j) i), st, []⟩ =
      pure (.inr ⟨.code rest, { st with stack := StackOps.push v st.stack }, []⟩) := by
  simp [body, stepM, dispatch, classify]

end Silmaril.Calculi.ForspElgot.Proofs
