module

public import Silmaril.Languages.Python.Core.Closure.Iterator.Defs

public section

namespace Silmaril.Languages.Python.Core.Closure.Iterator

theorem acquire_live {heap : Heap} {identity : CellId} {items : Elements}
    (live : remaining? heap identity = some items) :
    acquire heap (.tupleIterator identity) = .ok (.reuse identity) := by
  simp [acquire, live]

theorem bindNext_live {heap : Heap} {identity : CellId} {items : Elements}
    (live : remaining? heap identity = some items) :
    bindNext heap (.tupleIterator identity) = .ok (.boundIteratorNext identity) := by
  simp [bindNext, live]

theorem prepareBoundNext_nullary (heap : Heap) (identity : CellId)
    (noList : listCursor? heap identity = none)
    (noRange : rangeCursor? heap .iterator identity = none)
    (noLive : liveCursor? heap identity = none) :
    prepareBoundNext heap identity [] = advance heap (.tupleIterator identity) := by
  simp [prepareBoundNext, noList, noRange, noLive]

theorem advance_live {heap : Heap} {identity : CellId} {first : Core.Module.TupleDispatch.Element}
    {rest : Elements} (live : remaining? heap identity = some (first :: rest)) :
    advance heap (.tupleIterator identity) = .ok (.advance identity first rest) := by
  simp [advance, live]

theorem advance_exhausted {heap : Heap} {identity : CellId}
    (live : remaining? heap identity = some []) :
    advance heap (.tupleIterator identity) = .error (.defined (.raisedInstance (.empty .stopIteration))) := by
  simp [advance, live]

theorem advanceList_live {heap : Heap} {identity : CellId} {receiver : FlatList} {index : Nat}
    {items : List ListMember} {item : ListMember}
    (cursor : listCursor? heap identity = some (.active receiver index))
    (live : heap.listMembers? receiver = some items) (found : items[index]? = some item) :
    advanceList heap identity = .ok (.advanceList identity (.active receiver (index + 1)) (some item)) := by
  simp [advanceList, cursor, live, found]
  rfl

theorem advanceList_reachesEnd {heap : Heap} {identity : CellId} {receiver : FlatList} {index : Nat}
    {items : List ListMember} (cursor : listCursor? heap identity = some (.active receiver index))
    (live : heap.listMembers? receiver = some items) (pastEnd : items[index]? = none) :
    advanceList heap identity = .ok (.advanceList identity .exhausted none) := by
  simp [advanceList, cursor, live, pastEnd]
  rfl

theorem advanceList_exhausted {heap : Heap} {identity : CellId}
    (cursor : listCursor? heap identity = some .exhausted) :
    advanceList heap identity = .error (.defined (.raisedInstance (.empty .stopIteration))) := by
  simp [advanceList, cursor]
  rfl

theorem acquire_rangeIterator_live {heap : Heap} {identity : CellId} {cursor : RangeCursor}
    (live : rangeCursor? heap .iterator identity = some cursor) :
    acquire heap (.rangeRef .iterator identity) = .ok (.reuseRange identity) := by
  simp [acquire, live]

theorem advanceRange_live {heap : Heap} {identity : CellId} {cursor next : RangeCursor} {item : Int}
    (live : rangeCursor? heap .iterator identity = some cursor) (read : cursor.advance = some (item, next)) :
    advanceRange heap identity = .ok (.advanceRange identity item next) := by
  simp [advanceRange, live, read]
  rfl

theorem advanceRange_exhausted {heap : Heap} {identity : CellId} {cursor : RangeCursor}
    (live : rangeCursor? heap .iterator identity = some cursor) (exhausted : cursor.advance = none) :
    advanceRange heap identity = .error (.defined (.raisedInstance (.empty .stopIteration))) := by
  simp [advanceRange, live, exhausted]
  rfl

end Silmaril.Languages.Python.Core.Closure.Iterator
