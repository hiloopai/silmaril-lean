module

public import Silmaril.Semantics.Domain.Parameterized.Indexed.Defs
public import Silmaril.Semantics.Elgot.Approximation.Thms

/-! # Iteration parameterized by a transition table

An entry either returns a value (`inl`) or continues at another key (`inr`).
The relational interpretation collects possible results of finite runs.
-/

@[expose] public section

namespace Silmaril.Semantics.Domain.Parameterized.Iteration

open OmegaCompletePartialOrder

universe u
variable {X Y : Type u}

/-- One step of the existing partial Kleisli loop, jointly continuous in the
table and the continuation. -/
noncomputable def partBody : (X → Part (Y ⊕ X)) × (X → Part Y) →𝒄 (X → Part Y) :=
  ContinuousHom.ofFun (fun z => Elgot.OrderedKleisli.unfoldLoop z.1 z.2) <|
    ωScottContinuous.of_apply₂ fun x => ContinuousHom.ωScottContinuous.bind
      ((ωScottContinuous.apply x).comp Prod.ωScottContinuous_fst)
      (ωScottContinuous.of_apply₂ fun
        | .inl _ => ωScottContinuous.const
        | .inr x' => (ωScottContinuous.apply x').comp Prod.ωScottContinuous_snd)

/-- Immediate consequences of the return and continuation rules. The table
can supply any number of alternatives at a key. -/
def relBody : (X → Set (Y ⊕ X)) × (X → Set Y) →o (X → Set Y) where
  toFun z x := {y | Sum.inl y ∈ z.1 x ∨ ∃ x', Sum.inr x' ∈ z.1 x ∧ y ∈ z.2 x'}
  monotone' _ _ h x _ hy := hy.imp (fun hr => h.1 x hr)
    (fun ⟨x', ht, hr⟩ => ⟨x', h.1 x ht, h.2 x' hr⟩)

end Silmaril.Semantics.Domain.Parameterized.Iteration
