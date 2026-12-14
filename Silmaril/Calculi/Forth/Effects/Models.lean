module

public import Silmaril.Calculi.Forth.Effects.Defs

/-! # Conservative instance and observations of primitive handlers -/

@[expose] public section

namespace Silmaril.Calculi.Forth.Effects

universe v
variable {A N P W : Type}

/-- Forget only the original primitive interpretation. -/
def Rules.ofMachine (M : Machine A N P) : Rules A N P := ⟨M.dict, M.test⟩

/-- Lift any original machine. Its world is inert. Rejection retains the input store. -/
def pureHandler (M : Machine A N P) : Handler A P W := fun p st =>
  match M.applyPrim p st.stack with
  | .ok t => .ok ⟨t, st.world⟩
  | .error e => .error e st

def Reply.outcome : Reply A W → Outcome A
  | .ok st => .ok st.stack
  | .error e _ => .error e

def Result.move : Result A N P W → Move A N P
  | .inl o => .halt o.outcome
  | .inr c => .more c.state

/-- Project to the original bounded observation, discarding the store on failure. -/
def Result.observe : Result A N P W → Option (Outcome A)
  | .inl o => some o.outcome
  | .inr _ => none

def Result.world : Result A N P W → W
  | .inl (.ok st) | .inl (.error _ st) => st.world
  | .inr c => c.world

/-- Exact possible-value semantics. Persistent state observable by subsequent
primitives must be threaded in the store for these bind laws to apply. -/
structure Support (m : Type → Type v) [Monad m] where
  returns {B : Type} : m B → B → Prop
  pure_iff {B : Type} (a b : B) : returns (pure a) b ↔ a = b
  bind_iff {B C : Type} (x : m B) (f : B → m C) (c : C) :
    returns (x >>= f) c ↔ ∃ b, returns x b ∧ returns (f b) c

variable {m : Type → Type v} [Monad m]

def Support.spec (O : Support m) (h : HandlerM m A P W) : PrimSpec A P W :=
  fun p st r => O.returns (h p st) r

def Support.identity : Support Id where
  returns x y := x = y
  pure_iff _ _ := Iff.rfl
  bind_iff x _ _ := ⟨fun h => ⟨x, rfl, h⟩, fun ⟨_, e, h⟩ => e.symm ▸ h⟩

def Support.optional : Support Option where
  returns x y := x = some y
  pure_iff _ _ := ⟨Option.some.inj, congrArg some⟩
  bind_iff _ _ _ := Option.bind_eq_some_iff

end Silmaril.Calculi.Forth.Effects
