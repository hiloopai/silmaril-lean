module

public import Silmaril.Logic.ACL2.X86Run.WithStep.CacheLookup.Check
public import Silmaril.Logic.ACL2.X86Run.Status.AppView.Thms
public import Silmaril.Logic.ACL2.X86Run.WithStep.CachedAddressResult.Thms
import Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.CacheLookup

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.CacheLookup

open Standard Object Status

theorem honsEqual_equation (x y : Object) :
    equal x y = eval Source.honsEqualFormals Source.honsEqual (by decide) ![x, y] := rfl

theorem honsAssocEqual_equation (key cache : Object) :
    honsAssocEqual key cache =
      eval Source.honsAssocEqualFormals Source.honsAssocEqual (by decide) ![key, cache] :=
  Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.CacheLookup.honsAssocEqual_equation key cache

theorem honsGet_equation (key cache : Object) :
    honsAssocEqual key cache =
      eval Source.honsGetFormals Source.honsGet (by decide) ![key, cache] := rfl

theorem readCache_equation (state : Object) :
    readCache state = eval Source.tlbFormals Source.tlb (by decide) (fun _ => state) := rfl

theorem readCacheA_equation (state : Object) :
    readCache state = eval Source.tlbAFormals Source.tlbA (by decide) (fun _ => state) := rfl

theorem readCache_of_rejected (state : Object) (h : recordP AppView.primitives state = false) :
    readCache state = Tlb.layout.marker := by
  rw [readCache, AppView.persistentRead_of_not_recordP _ _ _ h]
  rfl

theorem lookup_equation (key cache : Object) :
    lookup key cache = eval Source.lookupFormals Source.lookup (by decide) ![key, cache] := rfl

attribute [local irreducible] Rip.logapp readCache honsAssocEqual

/-- Compose the pinned lookup with the landed result selector on all standard objects. -/
theorem select_equation (linear key state miss : Object) :
    selectResult linear key state miss =
      eval Source.selectFormals Source.select (by decide) ![linear, key, state, miss] := rfl

theorem select_present (linear key state miss : Object) (present : lookup key (readCache state) ≠ nil) :
    selectResult linear key state miss =
      ofList [nil, CachedAddressResult.cachedAddress linear (lookup key (readCache state)), state] :=
  CachedAddressResult.select_present linear _ state miss present

end Silmaril.Logic.ACL2.X86Run.WithStep.CacheLookup
