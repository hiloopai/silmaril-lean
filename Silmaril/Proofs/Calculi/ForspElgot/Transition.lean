module

public import Silmaril.Calculi.ForspElgot.Defs
public import Silmaril.Proofs.Calculi.ForspElgot.Iteration

/-! # The one-step interface to Forsp dispatch -/

public section
namespace Silmaril.Calculi.ForspElgot.Proofs

open Forsp Elgot

universe u v

variable {S D P E K W : Type} {m : Type → Type u} {n : Type → Type v}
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

/-- Run one force without inspecting the suffix. An active call records
the environment that will be restored if control reaches the suffix. -/
private abbrev Phase (S D P E K W : Type) :=
  (Obj S D P × Store E K W) ⊕ (Config S D P E K W × E)

private def enter (rest : Obj S D P) (k : List (Obj S D P × E)) :
    Phase S D P E K W → Config S D P E K W
  | .inl (v, st) => ⟨.force v rest, st, k⟩
  | .inr (c, env) => c.save ((rest, env) :: k)

private def leave (rest : Obj S D P) (k : List (Obj S D P × E)) :
    Outcome S E K W → Outcome S E K W ⊕ Config S D P E K W
  | .ok st => .inr ⟨.code rest, st, k⟩
  | .error e => .inl (.error e)

private def phase : Phase S D P E K W → m (Outcome S E K W ⊕ Phase S D P E K W)
  | .inl (.prim p, st) => h p st >>= fun
    | (.next, out) => pure (.inl (.ok out))
    | (.force v, out) => pure (.inr (.inl (v, out)))
    | (.compute b, out) => pure (.inr (.inr (⟨.code b, out, []⟩, out.env)))
    | (.fail e, out) => pure (.inl (.error (e, out)))
  | .inl (.closure b env _, st) =>
    pure (.inr (.inr (⟨.code b, { st with env := EnvOps.load env }, []⟩, st.env)))
  | .inl (v, st) => pure (.inl (.ok { st with stack := StackOps.push v st.stack }))
  | .inr (c, env) => stepM rules h c >>= fun
    | .done st => pure (.inl (.ok { st with env }))
    | .error e st => pure (.inl (.error (e, st)))
    | .more c' => pure (.inr (.inr (c', env)))

private theorem phase_square (rest : Obj S D P) (k : List (Obj S D P × E))
    (x : Phase S D P E K W) :
    body rules h (enter rest k x) =
      phase rules h x >>= pure ∘ Sum.elim (leave rest k) (Sum.inr ∘ enter rest k) := by
  rcases x with ⟨v, st⟩ | ⟨c, env⟩
  · cases v with
    | prim p =>
      simp only [enter, phase, body, stepM, dispatch, bind_assoc, pure_bind]
      apply bind_congr
      rintro ⟨act, out⟩
      cases act <;> simp [classify, resume, enter, leave, Config.save]
    | _ => simp [phase, enter, body, stepM, dispatch, leave, classify, Config.save]
  · simp only [enter, phase, body, stepM_save, bind_assoc, pure_bind]
    apply bind_congr
    intro r
    cases r <;> simp [enter, leave, Result.save, classify]

variable [Iterate m] [LawfulElgotMonad m]

theorem code_nil (st : Store E K W) : code rules h .nil st = pure (.ok st) := by
  unfold code denoteConfig
  rw [congrFun (LawfulElgotMonad.fixpoint _) _, body_nil, pure_bind]
  rfl

theorem denoteConfig_force (v rest : Obj S D P) (st : Store E K W) (k : List (Obj S D P × E)) :
    denoteConfig rules h ⟨.force v rest, st, k⟩ =
      applyValue rules h v st >>= after (fun s => denoteConfig rules h ⟨.code rest, s, k⟩) := by
  have split (tail : Obj S D P) (frames : List (Obj S D P × E)) :
      denoteConfig rules h ⟨.force v tail, st, frames⟩ =
        iter (phase rules h) (.inl (v, st)) >>=
          after (fun s => denoteConfig rules h ⟨.code tail, s, frames⟩) := by
    refine (iter_transfer _ _ _ _ (phase_square rules h tail frames) (.inl (v, st))).trans ?_
    apply bind_congr
    intro r
    cases r <;> rfl
  have empty : after (code rules h .nil) = pure := by
    funext r
    cases r <;> simp [after, code_nil]
  unfold applyValue
  rw [split rest k, split .nil []]
  change _ = (iter (phase rules h) (.inl (v, st)) >>= after (code rules h .nil)) >>= _
  rw [empty, bind_pure]

theorem unfold_config (c : Config S D P E K W) :
    denoteConfig rules h c = body rules h c >>= Sum.elim pure (denoteConfig rules h) :=
  congrFun (LawfulElgotMonad.fixpoint (body rules h)) c

theorem code_quote (v rest : Obj S D P) (i j : Nat) (st : Store E K W) :
    code rules h (.pair (.sym rules.quote) (.pair v rest j) i) st =
      code rules h rest { st with stack := StackOps.push v st.stack } := by
  unfold code
  rw [unfold_config, body_quote, pure_bind]
  rfl

theorem code_symbol (x : S) (hx : x ≠ rules.quote) (rest : Obj S D P) (i : Nat)
    (st : Store E K W) :
    code rules h (.pair (.sym x) rest i) st = match EnvOps.lookup x st.env with
      | none => pure (.error (.unbound x, st))
      | some v => applyValue rules h v st >>= after (code rules h rest) := by
  unfold code
  rw [unfold_config]
  cases hv : EnvOps.lookup x st.env <;>
    simp [body, stepM, dispatch, hx, hv, classify, denoteConfig_force]

theorem code_word (v : Obj S D P) (hv : v ≠ .sym rules.quote) (rest : Obj S D P)
    (i : Nat) (st : Store E K W) :
    code rules h (.pair v rest i) st =
      code rules h (.pair v .nil i) st >>= after (code rules h rest) := by
  cases v with
  | sym x =>
    have hx : x ≠ rules.quote := fun h => hv (congrArg Obj.sym h)
    have empty : after (code rules h .nil) = pure := by
      funext r
      cases r <;> simp [after, code_nil]
    rw [code_symbol _ _ _ hx, code_symbol _ _ _ hx, empty]
    cases EnvOps.lookup x st.env <;> simp [after]
  | _ =>
    unfold code
    rw [unfold_config, unfold_config rules h ⟨.code (.pair _ .nil i), st, []⟩]
    simp only [body, stepM, dispatch, pure_bind, Function.comp_apply, classify, Sum.elim_inr]
    rw [unfold_config rules h ⟨.code .nil, _, []⟩, body_nil, pure_bind]
    simp [after]

theorem force_prim (p : P) (rest : Obj S D P) (st : Store E K W) (k : List (Obj S D P × E)) :
    denoteConfig rules h ⟨.force (.prim p) rest, st, k⟩ =
      h p st >>= fun a => Sum.elim pure (denoteConfig rules h) (classify (resume rest k a)) := by
  rw [unfold_config]
  simp [body, stepM, dispatch]

theorem force_closure (b rest : Obj S D P) (env : Env S D P) (i : Nat)
    (st : Store E K W) (k : List (Obj S D P × E)) :
    denoteConfig rules h ⟨.force (.closure b env i) rest, st, k⟩ =
      denoteConfig rules h ⟨.code b, { st with env := EnvOps.load env }, (rest, st.env) :: k⟩ := by
  rw [unfold_config]
  simp [body, stepM, dispatch, classify]

end Silmaril.Calculi.ForspElgot.Proofs
