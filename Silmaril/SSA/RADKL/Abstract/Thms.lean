module

public import Silmaril.SSA.RADKL.Abstract.Defs
public import Silmaril.SSA.RADKL.Bridge.Thms
import Silmaril.Proofs.SSA.RADKL.Adequacy

/-! Comparison with inclusion of DKL abstract denotations, using the
retroactive presentation in the full ESOP paper, Lemma 7.4. -/

@[expose] public section

namespace SSA.RADKL

open Nom Silmaril.SSA.RAMovingFrame

variable {n : ℕ} {V X Y : Type} {μ : Mem n V} {a b w : View n} {xs : List (Mem n V)}
  {p q : Code n V X} {t u : Trace n V} {r : X}

theorem Abstract.valid (h : Abstract p t r) : t.Valid := Proofs.abstract_valid h

/-- Every abstract rewrite ends with at least one local message. -/
theorem AbstractStep.active (step : AbstractStep t u) (v : t.Valid) : u.Active :=
  Proofs.step_active step v

/-- Abstract closure adds no passive traces. -/
theorem diagonal_iff : Abstract p (diagonal a xs w) r ↔ denote p a xs w r :=
  Proofs.diagonal_iff

/-- Read-only programs can have additional abstract traces. Those traces
do not alter which pairs of such programs are ordered. -/
theorem abstract_iff_concrete : Refines p q ↔ Included p q := Proofs.abstract_iff_concrete

/-- Evaluation lemma for an arbitrary single-transition abstract trace.
The output memory may include local publications, even for a pure program. -/
theorem Abstract.evaluation {θ : Mem n V} (tr : Abstract p ⟨a, [(μ, θ)], w⟩ r) :
    ∃ b, Eval μ p a b r := Proofs.evaluation tr

/-- Directional adequacy for a ground result. -/
theorem Refines.adequate (ref : Refines p q) (hm : ValidMem μ) (ha : Down μ a)
    (ev : Eval μ p a b r) : ∃ d, Eval μ q a d r :=
  (abstract_iff_concrete.mp ref).adequate hm ha ev

/-- Contextual closure for read-only decision trees. -/
theorem Refines.bind {f g : X → Code n V Y} (pq : Refines p q)
    (fg : ∀ x, Refines (f x) (g x)) : Refines (p.bind f) (q.bind g) :=
  abstract_iff_concrete.mpr ((abstract_iff_concrete.mp pq).bind fun x => abstract_iff_concrete.mp (fg x))

variable [Nominal ℕ V] [Nominal ℕ X] [Finite V]

/-- Observable values of abstract single-transition traces agree with
actual pinned exits from the represented *opening* state. -/
theorem value_iff_exit {c : Tick n} {h : RA.WStore ℕ V} (rep : Represents c μ a h) :
    (∃ θ w, Abstract p ⟨a, [(μ, θ)], w⟩ r) ↔ ∃ l, (raW ℕ V).Exits (lower p) h ∅ r l :=
  Proofs.value_iff_exit rep

/-- Main equivalence. Neither store comparison nor timestamp encoding is
an assumption. All valid memories admit a packing by `represents_exists`. -/
theorem abstract_iff_log : Refines p q ↔
    ∀ h ∈ compatible n V, LogRefAt false (lower p) (lower q) h :=
  abstract_iff_concrete.trans included_iff_log

/-- Krishnaswami's original fixed-frame refinement implies DKL inclusion.
See `Boundary.abstract_strict` for failure of the converse. -/
theorem refines_abstract (ref : (raW ℕ V).Refines (lower p) (lower q) (compatible n V)) :
    Refines p q := abstract_iff_concrete.mpr (refines_included ref)

/-- The same implication holds from the original moving-frame order. -/
theorem along_abstract (ref : ∀ h ∈ compatible n V, (raW ℕ V).RefAlong (lower p) (lower q) h) :
    Refines p q := abstract_iff_concrete.mpr (along_included ref)

end SSA.RADKL
