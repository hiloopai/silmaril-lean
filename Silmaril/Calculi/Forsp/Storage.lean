module

public import Silmaril.Calculi.Forsp.Machine

/-!
# Storage contracts

Execution needs only `EnvOps` and `StackOps`. To refine the list
semantics, an implementation must respect their observable views. No
inverse law on hidden representation details is required.
-/

@[expose] public section
namespace Silmaril.Calculi.Forsp

variable {S D P E K V W X : Type}

class LawfulEnv (S V : outParam Type) (E : Type) [DecidableEq S] [EnvOps S V E] : Prop where
  lookup_view (x : S) (e : E) : EnvOps.lookup x e = lookup x (EnvOps.view e)
  view_bind (x : S) (v : V) (e : E) : EnvOps.view (EnvOps.bind x v e) = (x, v) :: EnvOps.view e
  view_load (xs : List (S × V)) : EnvOps.view (EnvOps.load xs : E) = xs

class LawfulStack (V : outParam Type) (K : Type) [StackOps V K] : Prop where
  view_push (v : V) (s : K) : StackOps.view (StackOps.push v s) = v :: StackOps.view s
  view_pop (s : K) :
    (StackOps.pop? s).map (fun (v, tail) => (v, StackOps.view tail)) =
      StackOps.pop? (StackOps.view s)
  view_load (xs : List V) : StackOps.view (StackOps.load xs : K) = xs

instance [DecidableEq S] : LawfulEnv S V (List (S × V)) where
  lookup_view _ _ := rfl
  view_bind _ _ _ := rfl
  view_load _ := rfl

instance : LawfulStack V (List V) where
  view_push _ _ := rfl
  view_pop s := by cases s <;> rfl
  view_load _ := rfl

/-- Array bindings grow at the end. Search backwards to find the latest one. -/
instance [DecidableEq S] : EnvOps S V (Array (S × V)) where
  lookup x e := e.findSomeRev? fun (k, v) => if x = k then some v else none
  bind x v e := e.push (x, v)
  view e := e.toList.reverse
  load xs := xs.reverse.toArray

instance : StackOps V (Array V) where
  push v s := s.push v
  pop? s := s.back?.map (fun v => (v, s.pop))
  view s := s.toList.reverse
  load xs := xs.reverse.toArray

variable [EnvOps S (Obj S D P) E] [StackOps (Obj S D P) K]

/-- The world projection can add the external state of an effect interpreter. -/
def Store.view (st : Store E K W) (world : W → X) : ListStore S D P X :=
  ⟨EnvOps.view st.env, StackOps.view st.stack, world st.world⟩

def Store.load (st : ListStore S D P W) : Store E K W :=
  ⟨EnvOps.load st.env, StackOps.load st.stack, st.world⟩

def Config.view (c : Config S D P E K W) (world : W → X) : ListConfig S D P X :=
  ⟨c.ctrl, c.store.view world, c.kont.map (fun (rest, e) => (rest, EnvOps.view e))⟩

def Config.load (c : ListConfig S D P W) : Config S D P E K W :=
  ⟨c.ctrl, c.store.load, c.kont.map (fun (rest, e) => (rest, EnvOps.load e))⟩

def Result.view (r : Result S D P E K W) (world : W → X) : ListResult S D P X :=
  match r with
  | .more c => .more (c.view world)
  | .done st => .done (st.view world)
  | .error e st => .error e (st.view world)

/-- Adapt a portable list handler. A specialized handler can avoid conversion
at primitive boundaries by proving `Implements` directly. -/
def adapt (f : ListHandler S D P W) : Handler S D P E K W := fun p st =>
  let reply := f p (st.view id)
  (reply.1, reply.2.load)

def Implements (h : Handler S D P E K W) (f : ListHandler S D P W) : Prop :=
  ∀ p st, ((h p st).1, (h p st).2.view id) = f p (st.view id)

/-- Convert only at the public boundary and on primitive calls and captures. -/
def runArray [DecidableEq S] (rules : Rules S W) (f : ListHandler S D P W)
    (fuel : Nat) (c : ListConfig S D P W) : ListResult S D P W :=
  let cfg : Config S D P (Array (S × Obj S D P)) (Array (Obj S D P)) W := c.load
  (run rules (adapt f) fuel cfg).view id

end Silmaril.Calculi.Forsp
