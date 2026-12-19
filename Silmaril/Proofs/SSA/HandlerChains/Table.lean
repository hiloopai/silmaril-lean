module

public import Silmaril.SSA.HandlerChains.Defs
import Silmaril.Proofs.SSA.HandlerChains.Senders

/-! # Lift derivations from the empty region table

Independent work on Neel Krishnaswami's *ssa-v2* base record equations.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/handler-chains.md`.
-/

public section

namespace SSA.HandlerChains.Proofs
open Ref SSA.Std BaseStructure
variable {N : Type} [DecidableEq N] [Infinite N]
local notation "I" => model N

/-- The original table has no members. No semantic assumptions are
needed just to reuse a derivation that did not use a new region equation. -/
theorem extend (T : Specs I) {j : Judg I (HeapTypicality.effects N)}
    (d : D (specs N) j) : D (extended T) j := by
  induction d with
  | ax _ _ h => exact h.elim
  | _ => rule_by_tag SSA.Ref.Der <;> assumption

variable {Γ : Ctx sig} {l : sig.LTy} {A : sig.Ty} {bs : List sig.Ty}
  {L : LTyR (model N) Γ l} {P Q : Assn (model N) (A :: Γ)} {p q : Chain N Γ l A bs}

theorem lift_anchors (T : Specs I) (h : Supported p q) : Anchors (extended T) p q := by
  induction bs generalizing A with
  | nil => trivial
  | cons B bs ih =>
    have send {r : RTm I (A :: Γ) (.arr B) .reg} (u : Sender N r) : Complete (extended T) r :=
      fun L P v => extend T (complete u L P v)
    exact ⟨h.1.imp send send, ih h.2⟩

end SSA.HandlerChains.Proofs
