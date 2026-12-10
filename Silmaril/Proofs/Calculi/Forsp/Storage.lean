module

public import Silmaril.Calculi.Forsp.Storage

public section
namespace Silmaril.Calculi.Forsp.Proofs

variable {S D P E K V W X : Type} [DecidableEq S]

private theorem lookupList (x : S) (es : List (S × V)) :
    es.findSome? (fun (k, v) => if x = k then some v else none) = lookup x es := by
  induction es with
  | nil => rfl
  | cons kv es ih =>
    obtain ⟨k, v⟩ := kv
    by_cases h : x = k <;> simp [lookup, h, ih]

theorem arrayEnv : LawfulEnv S V (Array (S × V)) where
  lookup_view x es := by
    change es.findSomeRev? _ = lookup x es.toList.reverse
    rw [Array.findSomeRev?_eq_findSome?_reverse, ← Array.findSome?_toList, Array.toList_reverse]
    exact lookupList x _
  view_bind _ _ _ := by simp [EnvOps.view, EnvOps.bind]
  view_load _ := by simp [EnvOps.view, EnvOps.load]

theorem arrayStack : LawfulStack V (Array V) where
  view_push _ _ := by simp [StackOps.view, StackOps.push]
  view_pop s := by
    cases h : s.back? with
    | none => rw [Array.back?_eq_none_iff.mp h]; rfl
    | some v =>
      obtain ⟨s, rfl⟩ := Array.back?_eq_some_iff.mp h
      simp [StackOps.pop?, StackOps.view]
  view_load _ := by simp [StackOps.view, StackOps.load]

variable [EnvOps S (Obj S D P) E] [StackOps (Obj S D P) K]
variable [LawfulEnv S (Obj S D P) E] [LawfulStack (Obj S D P) K]

theorem storeLoad (st : ListStore S D P W) :
    (st.load : Store E K W).view id = st := by
  simp [Store.view, Store.load, LawfulEnv.view_load, LawfulStack.view_load]

theorem configLoad (c : ListConfig S D P W) :
    (c.load : Config S D P E K W).view id = c := by
  simp [Config.view, Config.load, storeLoad, Function.comp_def, LawfulEnv.view_load]

theorem adaptImplements (f : ListHandler S D P W) :
    Implements (adapt f : Handler S D P E K W) f := by
  intro p st
  simp only [adapt, storeLoad]
  rfl

variable (world : W → X)

omit [DecidableEq S] [LawfulEnv S (Obj S D P) E] [LawfulStack (Obj S D P) K] in
theorem resumeView (rest : Obj S D P) (k : List (Obj S D P × E))
    (reply : Action S D P × Store E K W) :
    (resume rest k reply).view world =
      resume rest (k.map (fun (body, e) => (body, EnvOps.view e)))
        (reply.1, reply.2.view world) := by
  obtain ⟨a, st⟩ := reply
  cases a <;> rfl

theorem dispatchView (rules : Rules S W) (target : Rules S X)
    (hq : rules.quote = target.quote)
    (ha : ∀ w, target.alloc (world w) = ((rules.alloc w).1, world (rules.alloc w).2))
    (c : Config S D P E K W) :
    dispatch target (c.view world) =
      (dispatch rules c).map (B := .lists S D P X) (fun r => r.view world) id id := by
  obtain ⟨ctrl, st, k⟩ := c
  cases ctrl with
  | force v rest =>
    cases v <;>
      simp [dispatch, Config.view, Store.view, Result.view, LawfulEnv.view_load,
        LawfulStack.view_push, StackOps.push, EnvOps.load]
  | code body =>
    cases body with
    | nil => cases k <;> rfl
    | sym | prim | closure | data => rfl
    | pair cmd rest i =>
      cases cmd with
      | sym x =>
        by_cases hx : x = rules.quote
        · cases rest <;>
            simp [dispatch, Config.view, Store.view, Result.view, ← hq, hx,
              LawfulStack.view_push, StackOps.push]
        · cases hv : lookup x (EnvOps.view st.env) <;>
            simp [dispatch, Config.view, Store.view, Result.view, ← hq, hx,
              LawfulEnv.lookup_view, hv, EnvOps.lookup]
      | nil | pair | prim | closure | data =>
        simp [dispatch, Config.view, Store.view, Result.view, ha, LawfulStack.view_push,
          StackOps.push, EnvOps.view]

variable {rules : Rules S W} {h : Handler S D P E K W} {f : ListHandler S D P W}

theorem stepView (impl : Implements h f) (c : Config S D P E K W) :
    (step rules h c).view id = step rules f (c.view id) := by
  unfold step
  rw [dispatchView id rules rules rfl (fun _ => rfl)]
  cases dispatch rules c with
  | transition => rfl
  | request p rest =>
    change (resume rest c.kont (h p c.store)).view id =
      resume rest (c.view id).kont (f p (c.store.view id))
    rw [resumeView, impl]
    rfl

theorem runView (impl : Implements h f) (n : Nat) (c : Config S D P E K W) :
    (run rules h n c).view id = run rules f n (c.view id) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [run, run, ← stepView impl]
    cases step rules h c with
    | more => exact ih _
    | done | error => rfl

theorem arrayRun (rules : Rules S W) (f : ListHandler S D P W) (n : Nat)
    (c : ListConfig S D P W) : runArray rules f n c = run rules f n c := by
  haveI : LawfulEnv S (Obj S D P) (Array (S × Obj S D P)) := arrayEnv
  haveI : LawfulStack (Obj S D P) (Array (Obj S D P)) := arrayStack
  unfold runArray
  rw [runView (adaptImplements f), configLoad]

end Silmaril.Calculi.Forsp.Proofs
