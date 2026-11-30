module

import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Retag.Thms
meta import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Retag.Defs

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20

private def base : Location := ⟨⟨0⟩, -2⟩
private def second : Location := base.shift 1
private def past : Location := base.shift 2
private def other : Location := ⟨⟨1⟩, -2⟩

private def aggregate : PointeeType :=
  .product [.fixedSize 1,
    .product [.reference (.ref false) (.unsafeCell (.fixedSize 99)), .unsafeCell (.fixedSize 1)],
    .union [.fixedSize 2, .unsafeCell (.fixedSize 1)],
    .sum [.fixedSize 2, .unsafeCell (.fixedSize 1)],
    .sum []]

private def traceRuns (ty : PointeeType) : Option (List (Int × Nat × Bool)) :=
  visitFreezeSensitive base ty (fun seen loc size frozen =>
    some (seen ++ [(loc.offset, size, frozen)])) []

-- The pointer hides its UnsafeCell. Products are visited left to right. A non-Freeze
-- union and sum are each one unfrozen region, including unused space and the discriminant.
#guard aggregate.size == 9
#guard !aggregate.isFreeze
#guard traceRuns aggregate ==
  some [(-2, 2, true), (0, 1, false), (1, 0, true), (1, 2, false), (3, 0, true),
    (3, 3, false), (6, 1, true)]
#guard traceRuns (.product [.union [.fixedSize 1, .fixedSize 3], .sum [.fixedSize 2]]) ==
  some [(-2, 6, true)]
#guard (FreezeRun.mask aggregate.freezeRuns) ==
  [true, true, false, false, false, false, false, false, true]

private def zero : PointeeType := .unsafeCell (.fixedSize 0)

-- A generic visitor still makes empty callbacks, even though reborrowN at width zero is a no-op.
#guard traceRuns zero == some [(-2, 0, true), (-2, 0, false), (-2, 0, true)]
#guard traceRuns (.product []) == some [(-2, 0, true)]
#guard (visitFreezeSensitive base zero (fun _ _ _ frozen => if frozen then some () else none) ()).isNone

private def mixed : PointeeType := .product [.fixedSize 1, .unsafeCell (.fixedSize 1)]
private def parent : Tag := .tagged 0
private def fresh : Tag := .tagged 8
private def root : Item := ⟨.unique, parent, none⟩
private def old : Item := ⟨.unique, .tagged 1, none⟩
private def protectedUnique : Item := ⟨.unique, .tagged 2, some 7⟩

private def memory : Memory where
  heap := (∅ : Heap).insert past (.int 42)
  stacks := (∅ : Stacks).insertMany
    [(base, [old, root]), (second, [protectedUnique, root]), (past, [old]), (other, [root])]

private def observe (result : Option (Tag × Memory × Nat)) :
    Option (Tag × Option Stack × Option Stack × Nat) :=
  result.map fun (tag, after, next) => (tag, after.stacks[base]?, after.stacks[second]?, next)

-- FnEntry uses the first active call as protector. Frozen bytes read and disable Unique
-- items above the parent. Unfrozen bytes insert SharedRW without removing the protected item.
private def shared : Option (Tag × Memory × Nat) :=
  retagMemory memory 8 [4, 7] base parent .fnEntry (.ref false) mixed

#guard decide (observe shared = some
  (fresh, some [⟨.sharedRO, fresh, some 4⟩, { old with permission := .disabled }, root],
    some [protectedUnique, ⟨.sharedRW, fresh, some 4⟩, root], 9))
#guard decide ((shared.map fun (_, after, _) =>
    (after.stacks[past]?, after.stacks[other]?, after.heap[past]?, after.heap[base]?)) =
  some (some [old], some [root], some (.int 42), none))

-- On the aggregate, the run classifications determine every resulting stack head.
private def aggregateMemory : Memory where
  heap := ∅
  stacks := (∅ : Stacks).insertMany ((base.range aggregate.size).map fun loc => (loc, [root]))

#guard decide ((retagMemory aggregateMemory 8 [4] base parent .default (.ref false) aggregate
  |>.map fun (_, after, _) => (base.range aggregate.size).map fun loc =>
    (after.stacks[loc]?.bind List.head?).map Item.permission) =
  some [some .sharedRO, some .sharedRO, some .sharedRW, some .sharedRW, some .sharedRW,
    some .sharedRW, some .sharedRW, some .sharedRW, some .sharedRO])

-- A sum is unfrozen as a unit even if its sole UnsafeCell has zero width.
private def readOnly : Memory := ⟨∅, (∅ : Stacks).insert base [⟨.sharedRO, parent, none⟩]⟩
#guard (retagMemory readOnly 8 [4] base parent .default (.ref false) (.sum [.fixedSize 0])).isSome
#guard (retagMemory readOnly 8 [4] base parent .default (.ref false) (.sum [zero])).isNone

-- The same active protector blocks a frozen read and a Unique write. A missing late
-- stack fails the whole retag after the successful low run.
#guard (retagMemory { memory with stacks := memory.stacks.insert base [protectedUnique, root] }
  8 [4, 7] base parent .default (.ref false) mixed).isNone
#guard (retagMemory { memory with stacks := memory.stacks.erase second }
  8 [4, 7] base parent .default (.ref false) mixed).isNone
#guard (retagMemory memory 8 [4, 7] base parent .default (.ref true) mixed).isNone

-- Two-phase and mutable raw use a uniform SharedRW run, including the frozen first offset.
#guard decide (observe (retagMemory memory 8 [4, 7] base parent .twoPhase (.ref true) mixed) =
  some (fresh, some [old, ⟨.sharedRW, fresh, none⟩, root],
    some [protectedUnique, ⟨.sharedRW, fresh, none⟩, root], 9))
#guard decide (observe (retagMemory memory 8 [4, 7] base parent .raw (.raw true) mixed) =
  some (.untagged, some [old, ⟨.sharedRW, .untagged, none⟩, root],
    some [protectedUnique, ⟨.sharedRW, .untagged, none⟩, root], 9))
#guard decide (observe (retagMemory memory 8 [4, 7] base parent .raw (.raw false) mixed) =
  some (.untagged, some [⟨.sharedRO, .untagged, none⟩, { old with permission := .disabled }, root],
    some [protectedUnique, ⟨.sharedRW, .untagged, none⟩, root], 9))
#guard decide (observe (retagMemory memory 8 [4, 7] base parent .fnEntry .box (.fixedSize 1)) =
  some (fresh, some [⟨.unique, fresh, none⟩, root], some [protectedUnique, root], 9))
#guard decide (observe (retagMemory memory 8 [4, 7] base parent .fnEntry (.ref true) (.fixedSize 1)) =
  some (fresh, some [⟨.unique, fresh, some 4⟩, root], some [protectedUnique, root], 9))

-- Skip and zero-size short circuits have no stack premises. RetagIS still requires a call head.
private def empty : Memory := ⟨∅, ∅⟩

#guard decide (observe (retagMemory empty 8 [4] base parent .fnEntry (.raw false) mixed) =
  some (parent, none, none, 8))
#guard decide (observe (retagMemory empty 8 [4] base parent .fnEntry (.ref false) zero) =
  some (parent, none, none, 8))
#guard decide (observe (retagMemory empty 8 [4] base parent .raw (.raw false) zero) =
  some (parent, none, none, 8))
#guard (retagMemory empty 8 [] base parent .fnEntry (.raw false) mixed).isNone
#guard (retagMemory empty 8 [] base parent .fnEntry (.ref false) zero).isNone

end Silmaril.Semantics.Rust.StackedBorrows.POPL20
