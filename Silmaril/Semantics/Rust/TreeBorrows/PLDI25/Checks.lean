module

import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Thms
meta import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Defs

namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25

-- Figs. 1–2 and the archive's initialization guard.
#guard applyAccessPerm .write .cousin false ⟨.initialized, .reservedIM⟩ ==
  some ⟨.initialized, .reservedIM⟩
#guard applyAccessPerm .write .cousin true ⟨.lazy, .reservedIM⟩ ==
  some ⟨.lazy, .disabled⟩
#guard applyAccessPerm .write .cousin true ⟨.initialized, .reservedIM⟩ == none
#guard applyAccessPerm .read (.ancestor true) false ⟨.initialized, .active⟩ ==
  some ⟨.initialized, .frozen⟩
#guard applyAccessPerm .read (.ancestor true) true ⟨.initialized, .active⟩ == none
#guard applyAccessPerm .read .cousin true ⟨.lazy, .active⟩ == some ⟨.lazy, .disabled⟩
#guard applyAccessPerm .read .cousin true ⟨.initialized, .disabled⟩ == none
#guard applyAccessPerm .read (.descendant false) true ⟨.lazy, .reserved true⟩ ==
  some ⟨.initialized, .reserved true⟩
#guard applyAccessPerm .write .self true ⟨.initialized, .reserved true⟩ == none
#guard applyAccessPerm .write .self false ⟨.initialized, .reserved true⟩ ==
  some ⟨.initialized, .active⟩

#guard accessRelation [0] [0, 1] == .descendant true
#guard accessRelation [0, 1, 2] [0] == .ancestor false
#guard accessRelation [0, 1] [0, 2] == .cousin
#guard accessRelation [0] [0] == .self

private def retagChild (pointer : PointerKind) (interiorMutable inRange : Bool) :
    Option (Tree × Tag) :=
  Tree.initial.retag [1] [] 0 pointer interiorMutable .fnEntry 1 inRange

-- Retag uses the fresh tag to initialize the right byte. Shared interior-mutable retags
-- are no-ops in the artifact. Even a default retag requires a live call in bor_step.
#guard retagChild .mutable true true ==
  some ([⟨[0], some ⟨1, .strong⟩, ⟨.initialized, .reserved false⟩⟩,
    ⟨[], none, ⟨.initialized, .active⟩⟩], [0])
#guard retagChild .box true false ==
  some ([⟨[0], some ⟨1, .weak⟩, ⟨.lazy, .reserved false⟩⟩,
    ⟨[], none, ⟨.initialized, .active⟩⟩], [0])
#guard retagChild .shared true true == some (Tree.initial, [])
#guard Tree.initial.retag [] [] 0 .mutable false .default 1 true == none

-- The same weak protector checks ordinary writes only during its call and at used bytes.
#guard (retagChild .box false true).bind
  (fun (tree, _) => tree.applyAccess [1] [] .write) == none
#guard (retagChild .box false true).bind
  (fun (tree, _) => tree.applyAccess [] [] .write) |>.isSome
#guard (retagChild .box false false).bind
  (fun (tree, _) => tree.applyAccess [1] [] .write) ==
    some [⟨[0], some ⟨1, .weak⟩, ⟨.lazy, .disabled⟩⟩, ⟨[], none, ⟨.initialized, .active⟩⟩]

-- Deallocation does the write even under a weak protector. An active strong protector
-- separately prevents deallocation, including when the deallocation uses the protected tag.
#guard (retagChild .box false true).bind (fun (tree, tag) => tree.checkDeallocate [1] tag) ==
  some ()
#guard (retagChild .box false true).bind (fun (tree, _) => tree.checkDeallocate [1] []) ==
  none
#guard (retagChild .mutable false true).bind (fun (tree, tag) => tree.checkDeallocate [1] tag) ==
  none
#guard (retagChild .mutable false false).bind (fun (tree, _) => tree.checkDeallocate [1] []) ==
  none

private def endTree : Tree :=
  [⟨[0, 0], none, ⟨.initialized, .frozen⟩⟩,
    ⟨[0], some ⟨1, .strong⟩, ⟨.initialized, .active⟩⟩,
    ⟨[1], none, ⟨.initialized, .frozen⟩⟩,
    ⟨[2], some ⟨1, .weak⟩, ⟨.lazy, .reserved false⟩⟩,
    ⟨[], none, ⟨.initialized, .active⟩⟩]

-- EndCall snapshots initialized permissions only, skips strict descendants, and
-- applies Active's implicit write to a cousin while the call is still active.
#guard endTree.protectorEndAccesses 1 == [([0], .write)]
#guard endTree.endCall [1, 2] 1 ==
  some ([⟨[0, 0], none, ⟨.initialized, .frozen⟩⟩,
    ⟨[0], some ⟨1, .strong⟩, ⟨.initialized, .active⟩⟩,
    ⟨[1], none, ⟨.initialized, .disabled⟩⟩,
    ⟨[2], some ⟨1, .weak⟩, ⟨.lazy, .disabled⟩⟩,
    ⟨[], none, ⟨.initialized, .active⟩⟩], [2])

private def endReadTree : Tree :=
  [⟨[0], some ⟨1, .strong⟩, ⟨.initialized, .reserved false⟩⟩,
    ⟨[1], some ⟨2, .weak⟩, ⟨.initialized, .active⟩⟩,
    ⟨[], none, ⟨.initialized, .active⟩⟩]

#guard endReadTree.protectorEndAccesses 1 == [([0], .read)]
#guard endReadTree.endCall [1, 2] 1 == none

-- The well-formedness premise of read persistence is needed. Two reads succeed
-- individually on this protected lazy Active state but fail when composed.
#guard applyAccessPerm .read .self true ⟨.lazy, .active⟩ |>.isSome
#guard applyAccessPerm .read .cousin true ⟨.lazy, .active⟩ |>.isSome
#guard (applyAccessPerm .read .self true ⟨.lazy, .active⟩).bind
  (applyAccessPerm .read .cousin true) == none

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25
