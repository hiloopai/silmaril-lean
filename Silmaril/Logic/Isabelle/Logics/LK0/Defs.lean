module

public import Silmaril.Logic.Consequence.Derivation.Thms
public import Silmaril.Logic.Consequence.Gentzen.Defs

/-!
# The common sequent rules of Isabelle2026 LK0

List concatenation instantiates the sequence variables of `Sequents.thy`. Both sides retain
order and multiplicity. This layer of `LK0.thy` works over arbitrary formulas, including
modal formulas. It has no `LK.thy` monotonicity or left congruence.
-/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.LK0

/-- A concrete sequence acts on the remaining tail, as in `Sequents.seq_tr`. -/
def sequence {F : Type} (xs : List F) : List F → List F := (xs ++ ·)

abbrev Sequent (F : Type) := List F × List F

structure Ops (F : Type) where
  bot : F
  neg : F → F
  conj : F → F → F
  disj : F → F → F
  imp : F → F → F

variable {F : Type}

/-- `True_def` and `iff_def` are expanded before inference. -/
def Ops.top (o : Ops F) : F := o.imp o.bot o.bot
def Ops.iff (o : Ops F) (p q : F) : F := o.conj (o.imp p q) (o.imp q p)

inductive Rule where
  | contRS | contLS | thinRS | thinLS | exchRS | exchLS | cut
  | basic | conjR | conjL | disjR | disjL | impR | impL | notR | notL | falseL
  deriving DecidableEq, Repr

/-- The structural and propositional schemata, with the premise order of `LK0.thy`. -/
inductive Step (o : Ops F) : Rule → List (Sequent F) → Sequent F → Prop where
  | contRS (h e s f) : Step o .contRS [(h, e ++ s ++ s ++ f)] (h, e ++ s ++ f)
  | contLS (h s g e) : Step o .contLS [(h ++ s ++ s ++ g, e)] (h ++ s ++ g, e)
  | thinRS (h e s f) : Step o .thinRS [(h, e ++ f)] (h, e ++ s ++ f)
  | thinLS (h s g e) : Step o .thinLS [(h ++ g, e)] (h ++ s ++ g, e)
  | exchRS (h e r s f) : Step o .exchRS [(h, e ++ r ++ s ++ f)] (h, e ++ s ++ r ++ f)
  | exchLS (h r s g e) : Step o .exchLS [(h ++ r ++ s ++ g, e)] (h ++ s ++ r ++ g, e)
  | cut (h e p) : Step o .cut [(h, e ++ [p]), (h ++ [p], e)] (h, e)
  | basic (h p g e f) : Step o .basic [] (h ++ p :: g, e ++ p :: f)
  | conjR (h e p q f) :
      Step o .conjR [(h, e ++ p :: f), (h, e ++ q :: f)] (h, e ++ o.conj p q :: f)
  | conjL (h p q g e) :
      Step o .conjL [(h ++ p :: q :: g, e)] (h ++ o.conj p q :: g, e)
  | disjR (h e p q f) :
      Step o .disjR [(h, e ++ p :: q :: f)] (h, e ++ o.disj p q :: f)
  | disjL (h p q g e) :
      Step o .disjL [(h ++ p :: g, e), (h ++ q :: g, e)] (h ++ o.disj p q :: g, e)
  | impR (h e p q f) :
      Step o .impR [(h ++ [p], e ++ q :: f)] (h, e ++ o.imp p q :: f)
  | impL (h p q g e) :
      Step o .impL [(h ++ g, e ++ [p]), (h ++ q :: g, e)] (h ++ o.imp p q :: g, e)
  | notR (h e p f) : Step o .notR [(h ++ [p], e ++ f)] (h, e ++ o.neg p :: f)
  | notL (h p g e) : Step o .notL [(h ++ g, e ++ [p])] (h ++ o.neg p :: g, e)
  | falseL (h g e) : Step o .falseL [] (h ++ o.bot :: g, e)

def system (o : Ops F) : Silmaril.Consequence.DerivationSystem (Sequent F) :=
  ⟨Rule, Step o⟩

/-- Pointwise multiple-conclusion truth. Quantifying over models gives `Gentzen.Valid`. -/
def Holds (v : F → Prop) (s : Sequent F) : Prop :=
  (∀ p ∈ s.1, v p) → ∃ q ∈ s.2, v q

structure ClassicalValuation (o : Ops F) (v : F → Prop) : Prop where
  bot : ¬ v o.bot
  neg : ∀ p, v (o.neg p) ↔ ¬ v p
  conj : ∀ p q, v (o.conj p q) ↔ v p ∧ v q
  disj : ∀ p q, v (o.disj p q) ↔ v p ∨ v q
  imp : ∀ p q, v (o.imp p q) ↔ (v p → v q)

end Silmaril.Logic.Isabelle.Logics.LK0
