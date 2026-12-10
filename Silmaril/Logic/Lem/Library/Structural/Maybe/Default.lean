module

public import Silmaril.Logic.Lem.Directives.Linker.Hooks
public import Silmaril.Logic.Lem.Recursion.Ranked.Inspect

/-! # Checking the two dependencies of Maybe's selected fromMaybe inline -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Structural.Maybe.Default
open Directives Recursion.Ranked

/-- At the pinned site the proposed body uses `Maybe.maybe` and `Function.id`.
Expand saved definitions once, using their checked schemes, symbol identities
and equations. Still compare against the original at the same key. -/
def verify : Linker.Verifier := fun w k sig c found b => letI := w.types; do
  guard (k == ["Maybe", "fromMaybe"])
  let u := Inline.expand (savedRules w).templates b
  let ⟨eq⟩ ← Linker.verifyStored w k sig c found u
  have e : u.value w.runtime = b.value w.runtime :=
    funext fun δ => Inline.eval_rules w.runtime δ _ (saved_agrees w) b _
  return ⟨e.symm.trans eq⟩

end Silmaril.Logic.Lem.Library.Structural.Maybe.Default
