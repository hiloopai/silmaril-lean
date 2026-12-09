module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumPayload.Defs
public import Silmaril.SSA.Isotope.LetIter.Defs

/-! # Typed runs of LetIter in code-valued choice models

`irun M d ρ` runs an exact LetIter derivation (loops included) with LetIter's
monadic semantics in the finite-history monad `CObs α Φ`: completed returns
and pending requests with their ordered typed exchanges, where `iter` is that
monad's Elgot iteration (the least fixed point of finite runs). It is the
LetIter counterpart of LetCase's `mrun`.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer

variable {α Φ : Type} [HasTy Φ (Ty α)]

/-- Run an exact LetIter derivation in a code-valued instruction model. -/
noncomputable def irun (M : Isotope.Semantics.InstructionModel (CVal α Φ) Φ (CObs α Φ))
    {n : Nat} {β : BoundCtx (Ty α) n} {t : ITm Empty Φ n} {A : Ty α}
    (d : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β t A) (ρ : Isotope.Semantics.BoundEnv (CVal α Φ) β) :
    CObs α Φ (CVal α Φ A) :=
  d.denote (CVal α Φ) M (fun x => x.elim) ρ

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
