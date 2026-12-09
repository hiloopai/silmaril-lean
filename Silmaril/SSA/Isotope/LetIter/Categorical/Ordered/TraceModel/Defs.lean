module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.SetModel.Defs
public import Silmaril.Semantics.NondeterministicTrace.Thms

/-! # Ordered Kleisli models of nondeterministic tagged traces

`KT W T` is the Kleisli category of `Tagged W T`: nondeterministic sets of
outcomes, each a return value or an incomplete tag `T`, together with a log in
the monoid `W`. Sequencing concatenates logs and keeps incomplete branches.
Iteration is the least fixed point of finite runs
(`NondeterministicTrace.Tagged.iter_eq_lfp`). `traceHomPreorder` orders arrows
by pointwise inclusion of outcome sets.

`KT` carries the existing strong Elgot Freyd structure of Kleisli categories of
lawful Elgot monads on `Type`. With `W` a free monoid of labelled exchanges
and `T` a type of pending requests, this is the order-carrying version of the
pending-request trace model.
-/

@[expose] public section

namespace Silmaril.Isotope.LetIter.Semantics.Categorical.Ordered.TraceModel

open CategoryTheory
open Silmaril.Semantics.NondeterministicTrace

/-- The Kleisli category of nondeterministic tagged traces. -/
abbrev KT (W T : Type) [Monoid W] := Kleisli (ofTypeMonad (Tagged W T))

/-- Pointwise inclusion of outcome sets. -/
instance traceHomPreorder {W T : Type} [Monoid W] (X Y : KT W T) : Preorder (X ⟶ Y) where
  le f g := ∀ x, Tagged.outcomes (f.of x) ⊆ Tagged.outcomes (g.of x)
  le_refl _ _ := subset_rfl
  le_trans _ _ _ hf hg x := (hf x).trans (hg x)

end Silmaril.Isotope.LetIter.Semantics.Categorical.Ordered.TraceModel
