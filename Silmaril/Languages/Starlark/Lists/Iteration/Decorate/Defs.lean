module

public import Silmaril.Languages.Starlark.Lists.Iteration.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.Iteration

/-- Visit a saved iteration sequence in order. Keep the exact yielded value
alongside its computed decoration, without allocating pairs in the heap. -/
def decorate (callback : Value → Meaning Value) : List Value → Meaning (List (Value × Value))
  | [] => pure []
  | item :: rest => do
    let key ← callback item
    let pairs ← decorate callback rest
    pure ((item, key) :: pairs)

/-- Collect at most `limit` values, then run a continuation with the source
iterator still live. On either exit restore the stack, not the reached heap. -/
def withCollected {α : Type} (limit : Nat) (cutoff : Nat → Error) (source : Value)
    (use : List Value → Meaning α) : Meaning α := do
  let (guard, cursor) ← acquireIterator source
  fun next => restoreIterators next.iterators <|
    (if cursor.remaining ≤ limit then use cursor.collect else throw (cutoff cursor.remaining))
      (enterIterator next guard)

end Silmaril.Languages.Starlark.Lists.Iteration
