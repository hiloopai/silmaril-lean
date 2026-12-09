module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.TraceModel.Defs
import Silmaril.Proofs.SSA.Isotope.LetIter.Categorical.Ordered.TraceModel

/-! # Kleisli tagged traces are an ordered strong Elgot model

`traceLaws`: the Kleisli category of `Tagged W T`, ordered by pointwise
inclusion of outcome sets, satisfies `Ordered.Laws`:
- Kleisli composition is monotone in both arguments, because sequencing is
  (`bind_mono`);
- whiskering and copairing are monotone;
- iteration is monotone. It is the least fixed point of the one-step unfolding
  (`Tagged.iter_eq_lfp`), and that unfolding is monotone in the body.

These are model facts about this monad, proved from its outcome description.
They are not consequences of the bare hom order.
-/

public section

namespace Silmaril.Isotope.LetIter.Semantics.Categorical.Ordered.TraceModel

open Silmaril.Semantics.NondeterministicTrace

variable {W T : Type} [Monoid W]

/-- Sequencing of tagged traces is monotone in both arguments. -/
theorem bind_mono {A B : Type} {p p' : Tagged W T A} {k k' : A → Tagged W T B}
    (hp : p.outcomes ⊆ p'.outcomes) (hk : ∀ a, (k a).outcomes ⊆ (k' a).outcomes) :
    (p >>= k).outcomes ⊆ (p' >>= k').outcomes :=
  bind_mono_proof hp hk

/-- Tagged-trace iteration is monotone in its body. -/
theorem iter_mono {A B : Type} {F G : A → Tagged W T (B ⊕ A)}
    (h : ∀ a, (F a).outcomes ⊆ (G a).outcomes) (a : A) :
    (Silmaril.Elgot.iter F a).outcomes ⊆ (Silmaril.Elgot.iter G a).outcomes :=
  iter_mono_proof h a

/-- **The tagged-trace Kleisli category is an ordered model.** -/
theorem traceLaws : Laws (KT W T) := traceLaws_proof

end Silmaril.Isotope.LetIter.Semantics.Categorical.Ordered.TraceModel
