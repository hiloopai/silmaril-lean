module

public import Silmaril.Calculi.Forsp.Storage
public import Silmaril.Calculi.Forsp.Spec

/-!
# Relational observations of monadic execution

An observation records a possible result and an external state change.
The state may be Unit when all effects live in the explicit world. No
observation laws are needed to execute `runM`.
-/

@[expose] public section
namespace Silmaril.Calculi.Forsp

class Observation (m : Type → Type) (H : Type) where
  observes {A : Type} : m A → H → A → H → Prop

export Observation (observes)

/-- Observations of a bind factor precisely through an intermediate
value and state. This allows partiality and branching. -/
class LawfulObservation (m : Type → Type) (H : Type) [Monad m] [Observation m H] : Prop where
  pure_iff {A : Type} (a b : A) (s t : H) :
    observes (pure a : m A) s b t ↔ a = b ∧ s = t
  bind_iff {A B : Type} (x : m A) (f : A → m B) (s : H) (b : B) (t : H) :
    observes (x >>= f) s b t ↔ ∃ a u, observes x s a u ∧ observes (f a) u b t

variable {S D P E K W H X : Type} {m : Type → Type}

instance : Observation (StateM H) H where
  observes act s a t := act.run s = (a, t)

instance : Observation Option Unit where
  observes act _ a _ := act = some a

instance : Observation Id Unit where
  observes act _ a _ := act = a

/-- Include a monad's external state in the specification world.
Thunk allocation changes only the original world. -/
def Rules.withState (rules : Rules S W) (H : Type) : Rules S (W × H) :=
  ⟨rules.quote, fun (w, s) =>
    let a := rules.alloc w
    (a.1, (a.2, s))⟩

variable [Observation m H]

/-- Induced relation for a list handler. Each step passes the new external
state to the next step, even if it enters a captured lexical scope. -/
def graphM (h : HandlerM m S D P (Env S D P) (Stack S D P) W) : PrimSpec S D P (W × H) :=
  fun p st reply =>
    ∃ a t, observes (h p ⟨st.env, st.stack, st.world.1⟩) st.world.2 a t ∧
      (a.1, ⟨a.2.env, a.2.stack, (a.2.world, t)⟩) = reply

variable [EnvOps S (Obj S D P) E] [StackOps (Obj S D P) K]

/-- Local proof obligations for refinement and reflection. `world` can
hide implementation details or combine explicit and external state. -/
structure ImplementsM (rules : Rules S W) (h : HandlerM m S D P E K W)
    (world : H → W → X) (target : Rules S X) (rel : PrimSpec S D P X) : Prop where
  quote : rules.quote = target.quote
  alloc (s : H) (w : W) :
    target.alloc (world s w) = ((rules.alloc w).1, world s (rules.alloc w).2)
  primitive (p : P) (st : Store E K W) (s : H) (reply : Action S D P × ListStore S D P X) :
    rel p (st.view (world s)) reply ↔
      ∃ a t, observes (h p st) s a t ∧ (a.1, a.2.view (world t)) = reply

end Silmaril.Calculi.Forsp
