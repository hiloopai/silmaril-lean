module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Observe.Defs

/-! # Encoded environments for whole-run comparison -/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice

open LambdaSSA.Semantics (Env)
open Silmaril.Isotope.Semantics (encodeValue BoundEnv)

variable {α Φ : Type}

/-- A raw environment encodes a typed one. -/
def Agree {n : Nat} {β : BoundCtx (Ty α) n} (env : Env (RAtom α Φ)) (ρ : BoundEnv (CVal α Φ) β) : Prop :=
  ∀ i : Fin n, env i.val = encodeValue _ (β.get i) (ρ i)

/-- The raw environment encoding a typed one. -/
def encEnv {n : Nat} {β : BoundCtx (Ty α) n} (ρ : BoundEnv (CVal α Φ) β) : Env (RAtom α Φ) :=
  fun i => if h : i < n then encodeValue _ (β.get ⟨i, h⟩) (ρ ⟨i, h⟩) else .unit

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice
