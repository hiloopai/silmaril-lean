module

public import Silmaril.Calculi.ForspImplementations.Elgot.Defs
public import Silmaril.Calculi.ForspImplementations.Refinement

public section
namespace Silmaril.Calculi.Forsp.Implementation.Proofs

open Elgot ForspElgot

universe u

variable {m : Type → Type u} [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]

/-- Naturality moves the exit map inside the loop. Uniformity then
changes the loop state, keeping the new exit type fixed. -/
private theorem iterMap {X Y R T : Type} (f : X → m (R ⊕ X)) (g : Y → m (T ⊕ Y))
    (k : X → Y) (o : R → T)
    (hs : ∀ x, g (k x) = Sum.map o k <$> f x) (x : X) :
    iter g (k x) = o <$> iter f x := by
  have comm : (mapReturn f (pure ∘ o) >=> liftPure (Sum.map id k)) = (liftPure k >=> g) := by
    funext a
    simp only [Bind.kleisliRight, liftPure, Function.comp_apply, pure_bind, hs, mapReturn,
      bind_assoc, ← bind_pure_comp]
    apply congrArg (Bind.bind (f a))
    funext t
    cases t <;> simp
  have hu := LawfulElgotMonad.uniformity _ _ k comm
  rw [← LawfulElgotMonad.naturality] at hu
  simpa [Bind.kleisliRight, liftPure, Function.comp_def] using (congrFun hu x).symm

variable {A B : Carriers} [DecidableEq A.S] [DecidableEq B.S]
variable [EnvOps A.S A.Value A.E] [StackOps A.Value A.K]
variable [EnvOps B.S B.Value B.E] [StackOps B.Value B.K]

theorem configMap (I : Interpretation A m) (J : Interpretation B m)
    (k : A.Config → B.Config) (r : A.Result → B.Result) (o : A.Outcome → B.Outcome)
    (hc : ∀ v, classify (r v) = Sum.map o k (classify v))
    (hs : ∀ c, stepM J.rules J.handler (k c) = r <$> stepM I.rules I.handler c) (c : A.Config) :
    J.config (k c) = o <$> I.config c := by
  apply iterMap (body I.rules I.handler) (body J.rules J.handler) k o _ c
  intro x
  simp only [body, hs, bind_map_left, map_bind, Function.comp_apply, map_pure, hc]

omit [LawfulElgotMonad m] in
theorem evalMap (I : Interpretation A m) (J : Interpretation B m)
    (o : A.Outcome → B.Outcome) (v : A.ValueObservation → B.ValueObservation)
    (hv : ∀ x, valueResult (o x) = v (valueResult x))
    (a : A.Value) (s : A.Store) (b : B.Value) (t : B.Store)
    (hc : J.config ⟨.code b, t, []⟩ = o <$> I.config ⟨.code a, s, []⟩) :
    J.eval b t = v <$> I.eval a s := by
  change (J.config _ >>= pure ∘ valueResult) = v <$> (I.config _ >>= pure ∘ valueResult)
  rw [hc, bind_map_left, map_bind]
  simp only [Function.comp_apply, map_pure, hv]

variable [LawfulEnv A.S A.Value A.E] [LawfulStack A.Value A.K]
variable {I : Interpretation A m} {J : Interpretation A.observed m}

omit [Iterate m] [LawfulElgotMonad m] in
theorem stepView (hp : I.Projects J) (c : A.Config) :
    stepM J.rules J.handler (c.view id) =
      (fun r => r.view id) <$> stepM I.rules I.handler c := by
  unfold stepM
  rw [← hp.1, dispatch_view id I.rules rfl (fun _ => rfl) c]
  cases Forsp.dispatch I.rules c with
  | transition u => simp
  | request p rest =>
    simp only [Dispatch.map_request, id_eq, Config.view, hp.2 p c.store, bind_map_left,
      map_bind, map_pure, resume_view]

omit [DecidableEq A.S] [LawfulEnv A.S A.Value A.E] in
theorem valueView (o : A.Outcome) :
    valueResult (A.viewOutcome o) = A.viewValue (valueResult o) := by
  cases o with
  | error e => rfl
  | ok st =>
    simp only [Carriers.viewOutcome, valueResult, Store.view]
    rw [← LawfulStack.view_pop st.stack]
    cases StackOps.pop? st.stack <;> rfl

end Silmaril.Calculi.Forsp.Implementation.Proofs
