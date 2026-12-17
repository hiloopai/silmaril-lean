module

public import Silmaril.Logic.ACL2.X86Run.WithStep.CacheLookup.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.CacheMiss

open Standard Object

abbrev Walk := Object → Object → Object → Object
abbrev Insert := Object → Object → Object

def honsAcons (key value cache : Object) : Object := cons (cons key value) cache

/-- The supplied walk result is destructured with total ACL2 MV-NTH. On success
the insertion receives the original cache extended by one entry and the walk's state. -/
def finish (insert : Insert) (key cache walkResult : Object) : Object :=
  let flag := (integer 0).mvNth walkResult
  let physical := (integer 1).mvNth walkResult
  let walkedState := (integer 2).mvNth walkResult
  if flag = nil then
    ofList [flag, physical, insert (honsAcons key (logtail (integer 12) physical) cache) walkedState]
  else ofList [flag, physical, walkedState]

def missResult (walk : Walk) (insert : Insert) (linear access state key cache : Object) : Object :=
  finish insert key cache (walk linear access state)

def withEntry (walk : Walk) (insert : Insert) (linear access state key cache entry : Object) : Object :=
  CachedAddressResult.selectResult linear entry state (missResult walk insert linear access state key cache)

/-- The key and two unproved operations are explicit. The cache passed into the
miss path is read before the walk, just as it is for the lookup. -/
def selectResult (walk : Walk) (insert : Insert) (linear access key state : Object) : Object :=
  let cache := CacheLookup.readCache state
  withEntry walk insert linear access state key cache (CacheLookup.lookup key cache)

end Silmaril.Logic.ACL2.X86Run.WithStep.CacheMiss
