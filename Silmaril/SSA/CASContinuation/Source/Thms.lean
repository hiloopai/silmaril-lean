module

public import Silmaril.SSA.CASContinuation.Source.Defs
import Silmaril.Proofs.SSA.CASContinuation.Source

/-! Substitution in actual one-hole contexts on the main thread.
The hypothesis concerns the path *to* the hole only. -/

public section
namespace SSA.CASContinuation

open Nom RAV CASChoice Designated.Ref
open scoped ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A] {P : Pure A} {i l : P.sig.LTy}

/-- Either a surrounding fork puts the literal closed hole in a child,
or a single closed label gives the continuation uniformly in the filling. -/
theorem classify (C : Context P i l) :
    InChild P i C ∨ ∃ t : CTm P.threads [] .nil l (.lab i),
      ∀ r, (C.plug r).den .unit = Tree.bind (r.den .unit) (t.den .unit) :=
  Proofs.classify C

variable (V : RA.View A) (m : Mem A)

/-- Any main-thread position of the Boolean hole, with any final label. -/
theorem flipCas_context {l : (tested A).sig.LTy} (C : Context (tested A) (.arr (.sum .unit .unit)) l)
    (main : ¬ InChild _ _ C) :
    Same (start _ C flipCas V) m (start _ C (primitive (tested A)) V) m :=
  Proofs.flipCas_context V m C main

/-- The same result for the numeric choice, in the unmodified signature. -/
theorem number_context {l : (standard A).sig.LTy} (C : Context (standard A) (.arr (.base .val)) l)
    (main : ¬ InChild _ _ C) :
    Same (start _ C number V) m (start _ C pick V) m :=
  Proofs.number_context V m C main

/-- The context separating the physical histories agrees in all four
run components with the return heap erased. -/
theorem publish_same : Same (plugged (flipCas (A := A)), Views.init V) m
    (plugged (primitive (tested A)), Views.init V) m :=
  Proofs.publish V m

end SSA.CASContinuation
