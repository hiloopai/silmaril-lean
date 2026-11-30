module

public import Silmaril.Semantics.NondeterministicTrace.Finite.Delimiter.Defs
import Silmaril.Proofs.Semantics.NondeterministicTrace.Delimiter.Extraction
import Silmaril.Proofs.Semantics.NondeterministicTrace.Delimiter.Ambiguity

/-! # Complete delimited traces determine the one-round outcomes -/

public section

namespace Silmaril.Semantics.NondeterministicTrace.Finite.Delimiter

open Silmaril.Elgot (iter)

universe u
variable {E S R : Type u} {decode : E → Option S}
  {f g : S → Finite (FreeMonoid E) (R ⊕ S)}

/-- A recovered terminal leaf keeps the original result. A recovered
backedge takes its payload from the next delimiter. -/
theorem recover_iter
    (marked : ∀ s x w, (x, w) ∈ (f s).outcomes → RoundWord decode s w)
    (finish : CanFinish f) (s : S) :
    recover decode (iter f s).outcomes = (f s).outcomes :=
  recover_iter_proof marked finish s

/-- Reflection is pointwise in the starting state. Terminating access is
needed at every possible backedge state of each body. -/
theorem step_eq_of_iter_eq_at
    (hf : ∀ s x w, (x, w) ∈ (f s).outcomes → RoundWord decode s w)
    (hg : ∀ s x w, (x, w) ∈ (g s).outcomes → RoundWord decode s w)
    (tf : CanFinish f) (tg : CanFinish g) {s : S} (h : iter f s = iter g s) :
    f s = g s :=
  outcomes_injective ((recover_iter hf tf s).symm.trans (h ▸ recover_iter hg tg s))

/-- Finite termination alone does not make round boundaries observable.
Grouping a repeat with one more round keeps complete traces and changes
one-round outcomes. This concerns trace observation only. -/
theorem complete_traces_ambiguous :
    ∃ f g : Unit → Finite (FreeMonoid Bool) (Unit ⊕ Unit),
      CanFinish f ∧ CanFinish g ∧
        (∀ x, (x, 1) ∉ (f ()).outcomes ∧ (x, 1) ∉ (g ()).outcomes) ∧
        iter f = iter g ∧ f () ≠ g () :=
  ambiguity_proof

end Silmaril.Semantics.NondeterministicTrace.Finite.Delimiter
