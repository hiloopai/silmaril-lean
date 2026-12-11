module

public import Silmaril.Logic.Lem.Indreln.Source.Comparison.Standard.Defs
public import Silmaril.Logic.Lem.Library.Collections.Ordered.Defs
import Silmaril.Logic.Lem.Elaboration.Shape.Thms

/-! # Comparing relations with an explicit HOL4 ordered-list interpretation -/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Source.Comparison.Setup
open Elaboration Library.Collections

variable (p : Standard.Prepared .hol) (arb : Ordered.Arbitrary) {r : Rules}

def orderedBase (i : Component (Ordered.policy p arb) r p.types) : Component p.rules r p.types :=
  let h : (Library.Collections.rules (Ordered.supply p arb) .hol).target = p.rules.target := rfl
  (Component.right h).trans i

/-- The extra installer handles a value specification. On relations
it defers to Standard for every scope and recursive checker. -/
theorem ordered_onRelations (i : Component (Ordered.policy p arb) r p.types) :
    AgreesOnRelations (Ordered.adapter p arb r i) (p.adapter r (orderedBase p arb i)) := by
  intro w hr hd s d pub go ts rs bodies node
  unfold Ordered.adapter; rw [Hooks.runInstallKeys_orElse]
  simp only [Hooks.runInstallKeys, Hooks.runInstall, node]; rfl

variable (a : Elaboration.Adapter r p.types) (h : r.target = (Ordered.policy p arb).target)

/-- Keep the earlier adapter in the priority check. The expression
checker, planning and all other jobs use the actual combined policy. -/
def overOrdered : Setup .hol :=
  let i := Component.refl (r.union (Ordered.policy p arb) h) (D := p.types)
  let base := (Component.right h).trans i
  let prior := a _ ((Component.left h).trans i)
  ⟨p, _, orderedBase p arb base, some prior, (a.combine (Ordered.adapter p arb) h).hooks,
    (ordered_onRelations p arb base).prepend prior⟩

theorem overOrdered_hooks : (overOrdered p arb a h).hooks =
    (a.combine (Ordered.adapter p arb) h).hooks := rfl

end Silmaril.Logic.Lem.Indreln.Source.Comparison.Setup
