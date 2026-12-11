module

public import Silmaril.Logic.Lem.Standard.GenericCompare.Defs
import Silmaril.Proofs.Logic.Lem.Standard.GenericCompare

/-! # Certifying the named comparison at every type assignment -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.GenericCompare

open Core Elaboration
open Library.Lists.Inline.Check (matchBody)
open VerifiedTargets.Emitted.Order (Inputs inputs?)

/-- No order laws are required. Each result identifies a unique branch
in the installed variant, even at a function carrier. -/
theorem eval {w : World} (L : Inputs w) (lib : @Sugar.Library w.types _ w.runtime)
    (δ : TyEnv 1) (less equal : (δ 0).carrier → (δ 0).carrier → Bool) (x y : (δ 0).carrier) (o : Ordering) :
    letI := w.types
    (body lib L).value w.runtime δ less equal x y = returned L rfl o ↔
      choose (less x y) (equal x y) = o :=
  Proofs.eval L lib δ less equal x y o

/-- Check the original saved body, its nominal constructors and the
inferred polymorphic scheme. A re-export must resolve to the same key.
Failure to recognize the body is inconclusive. -/
def validate? {t ss} (d : Linked t ss) (path : Key := key) : Option (Certified d path) := do
  let w := d.development.world
  let u ← Shallow.value? d.development path scheme
  if canonical : u.key = key then
    let old ← w.bodyAt key
    let L ← inputs? d
    let h := d.development.files.extension
    let lib := Sugar.Library.mk (w.dataIncludes h.rules_eq rfl) (w.listsIncludes h.rules_eq rfl)
    let ⟨agrees⟩ ← matchBody w.symbolEq (canonical ▸ u.found) (body lib L) old
    return ⟨u, canonical, L, by exact Proofs.checked L lib h.types_eq agrees⟩
  else none

end Silmaril.Logic.Lem.Standard.GenericCompare
