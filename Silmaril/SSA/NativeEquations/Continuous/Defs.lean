module

public import Silmaril.SSA.Krishnaswami.Dom.ContMonad.Thms
public import Silmaril.Semantics.Elgot.Defs

/-! # Neel Krishnaswami's ω-continuous monads as native interpreters -/

@[expose] public section

namespace SSA.NativeEquations.Continuous

universe u

variable (M : ContMonad.{u})

/-- Retain the source carrier, identifying the chosen monad for instance search. -/
@[implicit_reducible] def Run (X : Type u) : Type u := M.T X

instance : Monad (Run M) where
  pure := M.ret
  bind := M.bind

instance : LawfulMonad (Run M) :=
  LawfulMonad.mk' _ M.bind_ret M.ret_bind M.bind_assoc

/-- Native iteration is the original indexed least fixed point with a unit parameter. -/
noncomputable instance : Silmaril.Elgot.Iterate (Run M) where
  iter f a := M.iter (Δ := PUnit) (fun p => f p.2) (PUnit.unit, a)

end SSA.NativeEquations.Continuous
