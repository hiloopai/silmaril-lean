module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.Lifted.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.TraceModel.Thms
import Silmaril.Proofs.SSA.Isotope.LetIter.Categorical.Ordered.Lifted

/-! # The lifted outcome order is an ordered strong Elgot model

`liftedLaws`: for any `TraceOrder W T`, the Kleisli category `KT W T` of
nondeterministic tagged traces, ordered pointwise by the lower lifting
`HLe` of the outcome order, satisfies `Ordered.Laws`. These are model facts
about the monad, proved from its outcome description as for
`TraceModel.traceLaws`, which is the case of equality orders:
- `bind_hmono`: sequencing is monotone in both arguments. A matched return
  has the same value, so the continuation is compared at that value; logs
  concatenate monotonically (`TraceOrder.wle_mul`);
- whiskering and copairing are monotone;
- `iter_hmono`: iteration is monotone, by induction on the finite runs
  that describe its outcomes (`Tagged.mem_iter`).
-/

public section

namespace Silmaril.Isotope.LetIter.Semantics.Categorical.Ordered.Lifted

open Silmaril.Semantics.NondeterministicTrace
open TraceModel (KT)

variable {W T : Type} [Monoid W] (O : TraceOrder W T)

/-- Sequencing is monotone in the lifted order. -/
theorem bind_hmono' {A B : Type} {p p' : Tagged W T A} {k k' : A → Tagged W T B}
    (hp : HLe O p p') (hk : ∀ a, HLe O (k a) (k' a)) : HLe O (p >>= k) (p' >>= k') :=
  bind_hmono O hp hk

/-- Iteration is monotone in the lifted order. -/
theorem iter_hmono' {A B : Type} {F G : A → Tagged W T (B ⊕ A)} (h : ∀ a, HLe O (F a) (G a)) (a : A) :
    HLe O (Silmaril.Elgot.iter F a) (Silmaril.Elgot.iter G a) :=
  iter_hmono O h a

/-- **The lifted order makes `KT W T` an ordered model.** -/
theorem liftedLaws : letI := liftedOrder O; Laws (KT W T) := liftedLaws_proof O

end Silmaril.Isotope.LetIter.Semantics.Categorical.Ordered.Lifted
