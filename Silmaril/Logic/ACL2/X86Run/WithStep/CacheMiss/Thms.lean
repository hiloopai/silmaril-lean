module

public import Silmaril.Logic.ACL2.X86Run.WithStep.CacheMiss.Check
public import Silmaril.Logic.ACL2.X86Run.WithStep.CacheLookup.Thms

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.CacheMiss

open Standard Object

theorem honsAcons_equation (walk : Walk) (insert : Insert) (key value cache : Object) :
    honsAcons key value cache = eval walk insert Source.honsAconsFormals Source.honsAcons
      (by rfl) ![key, value, cache] := rfl

attribute [local irreducible] Object.mvNth Object.logtail Status.Rip.logapp

theorem miss_equation (walk : Walk) (insert : Insert) (linear access state key cache : Object) :
    missResult walk insert linear access state key cache =
      eval walk insert Source.missFormals Source.miss (by rfl) ![linear, access, state, key, cache] := rfl

/-- The checked cache selector consumes the original miss binder as its NIL continuation. -/
theorem entry_equation (walk : Walk) (insert : Insert) (linear access state key cache entry : Object) :
    withEntry walk insert linear access state key cache entry =
      eval walk insert Source.entryFormals Source.entry (by rfl) ![linear, access, state, key, cache, entry] := by
  unfold withEntry CachedAddressResult.selectResult
  rw [miss_equation]
  rfl

/-- Plug the source-checked miss binder into the existing persistent cache reader and lookup. -/
theorem select_equation (walk : Walk) (insert : Insert) (linear access key state : Object) :
    selectResult walk insert linear access key state =
      eval walk insert Source.entryFormals Source.entry (by rfl)
        ![linear, access, state, key, CacheLookup.readCache state,
          CacheLookup.lookup key (CacheLookup.readCache state)] :=
  entry_equation walk insert linear access state key _ _

theorem select_compose (walk : Walk) (insert : Insert) (linear access key state : Object) :
    selectResult walk insert linear access key state =
      CacheLookup.selectResult linear key state
        (missResult walk insert linear access state key (CacheLookup.readCache state)) := rfl

end Silmaril.Logic.ACL2.X86Run.WithStep.CacheMiss
