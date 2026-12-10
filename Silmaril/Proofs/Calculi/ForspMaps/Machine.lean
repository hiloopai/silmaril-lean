module

public import Silmaril.Proofs.Calculi.ForspMaps.Structure
public import Silmaril.Calculi.Forsp.Reference

public section
namespace Silmaril.Calculi.Forsp.Map.Proofs

variable {S D P W S' D' P' W' : Type} (f : Map S D P W S' D' P' W')

theorem resumeMap (rest : Obj S D P) (k : List (Obj S D P × Env S D P))
    (u : Action S D P × ListStore S D P W) :
    resume (f.obj rest) (f.frames k) (f.reply u) = f.result (resume rest k u) := by
  obtain ⟨a, st⟩ := u
  cases a <;> rfl

theorem popNameMap (st : ListStore S D P W) :
    popName (f.store st) = f.reply (popName st) := by
  obtain ⟨e, xs, w⟩ := st
  cases xs with
  | nil => rfl
  | cons v vs => cases vs <;> cases v <;> rfl

variable [DecidableEq S] [DecidableEq S']

theorem pushNameMap (hi : Function.Injective f.sym) (st : ListStore S D P W) :
    pushName (f.store st) = f.reply (pushName st) := by
  obtain ⟨e, xs, w⟩ := st
  cases xs with
  | nil => rfl
  | cons v vs =>
    cases v with
    | sym x =>
      simp only [pushName, store, List.map_cons, obj, lookupEnv f hi]
      cases lookup x e <;> rfl
    | nil | data | prim | pair | closure => rfl

variable {f} {r : Rules S W} {t : Rules S' W'}

theorem dispatchMap (hr : f.Respects r t) (c : ListConfig S D P W) :
    dispatch t (f.config c) = (dispatch r c).map f.result (Prod.map f.prim f.obj) := by
  obtain ⟨ctrl, st, k⟩ := c
  cases ctrl with
  | force v rest => cases v <;> rfl
  | code body =>
    cases body with
    | nil => cases k <;> rfl
    | sym | data | prim | closure => rfl
    | pair cmd rest i =>
      cases cmd with
      | data | prim | closure => rfl
      | nil | pair =>
        simp only [dispatch, config, control, obj, store, hr.alloc]
        rfl
      | sym x =>
        simp only [dispatch, config, control, obj, store, ← hr.quote, hr.injective.eq_iff]
        by_cases hx : x = r.quote
        · simp only [ite_eq_left hx]
          cases rest <;> rfl
        · simp only [ite_eq_right hx, EnvOps.lookup, lookupEnv f hr.injective]
          cases lookup x st.env <;> rfl

variable {m : Type → Type} [Monad m] [LawfulMonad m]
variable {h : HandlerM m S D P (Env S D P) (Stack S D P) W}
variable {j : HandlerM m S' D' P' (Env S' D' P') (Stack S' D' P') W'}

theorem stepMMap (hr : f.Respects r t) (hh : f.CommutesM h j) (c : ListConfig S D P W) :
    stepM t j (f.config c) = f.result <$> stepM r h c := by
  unfold stepM
  rw [dispatchMap hr]
  cases dispatch r c with
  | inl => simp [Sum.map]
  | inr req =>
    obtain ⟨p, rest⟩ := req
    simp only [Sum.map_inr, Prod.map, config, hh p c.store, bind_map_left, map_bind, map_pure, resumeMap]

theorem runMMap (hr : f.Respects r t) (hh : f.CommutesM h j) (n : Nat) (c : ListConfig S D P W) :
    runM t j n (f.config c) = f.result <$> runM r h n c := by
  induction n generalizing c with
  | zero => simp [runM, result]
  | succ n ih =>
    rw [runM, runM, stepMMap hr hh, bind_map_left, map_bind]
    apply congrArg (Bind.bind (stepM r h c))
    funext u
    cases u with
    | more => exact ih _
    | done | error => simp [result]

end Silmaril.Calculi.Forsp.Map.Proofs
