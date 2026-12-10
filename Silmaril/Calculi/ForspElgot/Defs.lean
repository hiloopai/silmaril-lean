module

public import Silmaril.Calculi.Forsp.Machine
public import Silmaril.Calculi.Forsp.Spec
public import Silmaril.Semantics.Elgot.Thms

/-! # Unbounded Forsp denotations -/

@[expose] public section
namespace Silmaril.Calculi.ForspElgot

open Forsp Elgot

universe u v

variable {S D P E K W : Type} {m : Type → Type u} {n : Type → Type v}

/-- Both alternatives retain the complete final store. On lists this is
definitionally the outcome used by `ForspTyped.Partial`. -/
abbrev Outcome (S E K W : Type) := Except (Fault S × Store E K W) (Store E K W)

/-- Only a live configuration becomes a recursive call. -/
def classify : Result S D P E K W → Outcome S E K W ⊕ Config S D P E K W
  | .more c => .inr c
  | .done st => .inl (.ok st)
  | .error e st => .inl (.error (e, st))

/-- Errors live inside the state transformer, so failing preserves changes. -/
abbrev EvalM (S E K W : Type) (m : Type → Type u) :=
  ExceptT (Fault S) (StateT (Store E K W) m)

/-- The raw result of a stateful command. -/
def commandResult : Outcome S E K W → Except (Fault S) Unit × Store E K W
  | .ok st => (.ok (), st)
  | .error (e, st) => (.error e, st)

/-- Read one result, retaining the rest of the stack. Empty success becomes
underflow at the final store. Existing faults take precedence. -/
def valueResult [StackOps (Obj S D P) K] :
    Outcome S E K W → Except (Fault S) (Obj S D P) × Store E K W
  | .error (e, st) => (.error e, st)
  | .ok st => match StackOps.pop? st.stack with
    | none => (.error .underflow, st)
    | some (v, tail) => (.ok v, { st with stack := tail })

/-- Extend a continuation by short-circuiting faults. -/
def after [Monad m] (k : Store E K W → m (Outcome S E K W)) :
    Outcome S E K W → m (Outcome S E K W)
  | .ok st => k st
  | .error e => pure (.error e)

/-- A monad morphism preserving the chosen iteration. No injectivity is required. -/
structure IterHom (m : Type → Type u) (n : Type → Type v) [Monad m] [Monad n] [Iterate m] [Iterate n] where
  map {A : Type} : m A → n A
  map_pure {A : Type} (a : A) : map (pure a) = pure a
  map_bind {A B : Type} (x : m A) (k : A → m B) :
    map (x >>= k) = map x >>= fun a => map (k a)
  map_iter {A B : Type} (f : A → m (B ⊕ A)) (a : A) :
    map (iter f a) = iter (fun x => map (f x)) a

variable [Monad m] [Iterate m] [Monad n] [Iterate n]

def IterHom.handler (φ : IterHom m n) (h : HandlerM m S D P E K W) :
    HandlerM n S D P E K W := fun p st => φ.map (h p st)

variable [DecidableEq S] [EnvOps S (Obj S D P) E] [StackOps (Obj S D P) K]
variable (rules : Rules S W) (h : HandlerM m S D P E K W)

/-- Local transitions are pure. A primitive supplies both a control action
and a store, in the effect monad. -/
def body (c : Config S D P E K W) : m (Outcome S E K W ⊕ Config S D P E K W) :=
  stepM rules h c >>= pure ∘ classify

/-- Interpret arbitrary live control and saved frames by complete iteration. -/
def denoteConfig : Config S D P E K W → m (Outcome S E K W) :=
  iter (body rules h)

/-- A computation with no outer continuation, observing all stack effects. -/
def code (expr : Obj S D P) (st : Store E K W) : m (Outcome S E K W) :=
  denoteConfig rules h ⟨.code expr, st, []⟩

/-- Apply a value in isolation. In particular this can enter a closure. -/
def applyValue (v : Obj S D P) (st : Store E K W) : m (Outcome S E K W) :=
  denoteConfig rules h ⟨.force v .nil, st, []⟩

/-- Restore a saved lexical environment only on a successful return. -/
def restore (env : E) : Outcome S E K W → Outcome S E K W
  | .ok st => .ok { st with env }
  | .error e => .error e

/-- The meaning of a primitive reply, before running the remaining code. -/
def respond : Action S D P × Store E K W → m (Outcome S E K W)
  | (.next, st) => pure (.ok st)
  | (.force v, st) => applyValue rules h v st
  | (.compute expr, st) => code rules h expr st >>= pure ∘ restore st.env
  | (.fail e, st) => pure (.error (e, st))

/-- A Forsp command as an ordinary monadic computation. -/
def denote (expr : Obj S D P) : EvalM S E K W m Unit :=
  ExceptT.mk fun st => code rules h expr st >>= pure ∘ commandResult

/-- An untyped Forsp expression in the state-and-exception monad. -/
def denoteValue (expr : Obj S D P) : EvalM S E K W m (Obj S D P) :=
  ExceptT.mk fun st => code rules h expr st >>= pure ∘ valueResult

/-! ## The bundled interface -/

/-- An effectful interpretation over the shared Forsp carrier bundle. -/
structure Interpretation (A : Carriers) (m : Type → Type u) where
  rules : Rules A.S A.W
  handler : A.P → A.Store → m A.Reply

/-- Commands and expressions share the same observable state and faults. -/
abbrev Computation (A : Carriers) (m : Type → Type u) := EvalM A.S A.E A.K A.W m

namespace Interpretation

variable {A : Carriers} (I : Interpretation A m)

def map (φ : IterHom m n) : Interpretation A n :=
  ⟨I.rules, φ.handler I.handler⟩

variable [DecidableEq A.S] [EnvOps A.S A.Value A.E] [StackOps A.Value A.K]

abbrev command (b : A.Value) : Computation A m Unit :=
  denote I.rules I.handler b

abbrev expression (b : A.Value) : Computation A m A.Value :=
  denoteValue I.rules I.handler b

end Interpretation

end Silmaril.Calculi.ForspElgot
