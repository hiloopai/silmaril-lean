module

import Silmaril.Cerberus.Bmc.InitializedLifetime.Translated.Thms

namespace CerberusLifetimeTranslated

open Silmaril.Cerberus.Bmc InitializedLifetime InitializedPointers Translated

private def globalPtr : ObjectFields := ⟨1, ⟨32288⟩⟩
private def localPtr : ObjectFields := ⟨2, ⟨32284⟩⟩

-- A valuation for regression, not a proof that the solver satisfied the roots.
private def checkpoint : Valuation where
  pointer
    | .localBind => some localPtr
    | .globalCreateBind | .globalBind | .weakBind => some globalPtr
  base
    | .globalBase => globalPtr.address
    | .localBase => localPtr.address
  guard := fun id => id == 5 || id == 4
  hb := fun _ _ => false

example : globalPtr.provenance ≠ localPtr.provenance ∧ pair 5 checkpoint.facts globalPtr localPtr = true :=
  emittedPair (v := checkpoint) ⟨rfl, rfl, rfl, rfl⟩ rfl rfl

-- Change only the base used by the local create. The final operands (and
-- pointwise result) are unchanged, but the local producer equation fails.
private def wrongProducer : Valuation := {checkpoint with base := fun _ => globalPtr.address}

example : pair 5 wrongProducer.facts globalPtr localPtr = true := rfl
example : ¬ Producers wrongProducer 1 2 := by
  intro h
  have he : some localPtr = some (⟨2, globalPtr.address⟩ : ObjectFields) := h.localCreate
  exact (by decide : some localPtr ≠ some (⟨2, globalPtr.address⟩ : ObjectFields)) he

-- Keep the global create and weak Load values, but miswire the intervening
-- global binding to a pointer with the same provenance and a wrong address.
private def wrongAlias : Valuation := {checkpoint with pointer := fun
  | .globalBind => some ⟨globalPtr.provenance, localPtr.address⟩
  | name => checkpoint.pointer name}

example : ¬ Producers wrongAlias 1 2 := by
  intro h
  have he : some globalPtr = some (⟨1, localPtr.address⟩ : ObjectFields) := h.bindWeak
  exact (by decide : some globalPtr ≠ some (⟨1, localPtr.address⟩ : ObjectFields)) he

end CerberusLifetimeTranslated
