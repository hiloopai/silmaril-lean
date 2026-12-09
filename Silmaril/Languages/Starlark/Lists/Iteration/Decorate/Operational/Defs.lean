module

public import Silmaril.Languages.Starlark.Lists.Iteration.Decorate.Defs
public import Silmaril.Languages.Starlark.Lists.Iteration.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Lists.Iteration

/-- One callback premise per reached item; a fault has no suffix premise. -/
inductive Decorates (calls : Value → State → Outcome Value → Prop) :
    List Value → State → Outcome (List (Value × Value)) → Prop where
  | empty {state : State} : Decorates calls [] state (.ok [] state)
  | keyError {item : Value} {rest : List Value} {state reached : State} {error : Error} : calls item state (.error error reached) →
      Decorates calls (item :: rest) state (.error error reached)
  | tailError {item key : Value} {rest : List Value} {state next reached : State} {error : Error} : calls item state (.ok key next) → Decorates calls rest next (.error error reached) →
      Decorates calls (item :: rest) state (.error error reached)
  | both {item key : Value} {rest : List Value} {state next reached : State} {pairs : List (Value × Value)} : calls item state (.ok key next) → Decorates calls rest next (.ok pairs reached) →
      Decorates calls (item :: rest) state (.ok ((item, key) :: pairs) reached)

/-- The continuation is reached only after successful acquisition and a size
check. Cursor collection precedes the continuation, without retiring the guard. -/
inductive WithCollected {α : Type} (limit : Nat) (cutoff : Nat → Error) (source : Value)
    (uses : List Value → State → Outcome α → Prop) : State → Outcome α → Prop where
  | acquireError {state next : State} {error : Error} : acquireIterator source state = .error error next →
      WithCollected limit cutoff source uses state (.error error next)
  | tooLong {state next : State} {guard : Option Address} {cursor : Cursor} : acquireIterator source state = .ok (guard, cursor) next → limit < cursor.remaining →
      WithCollected limit cutoff source uses state
        (restoreIterators next.iterators (.error (cutoff cursor.remaining) (enterIterator next guard)))
  | reached {state next : State} {guard : Option Address} {cursor : Cursor} {items : List Value} {out : Outcome α} : acquireIterator source state = .ok (guard, cursor) next → cursor.remaining ≤ limit →
      CursorCollects cursor items → uses items (enterIterator next guard) out →
      WithCollected limit cutoff source uses state (restoreIterators next.iterators out)

end Silmaril.Languages.Starlark.Lists.Iteration
