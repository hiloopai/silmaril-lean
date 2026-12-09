module

meta import Silmaril.Cerberus.Bmc.Preexec.ActionMap.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.MapWrites.Scoped.Thms

open Silmaril.Cerberus.Bmc.Preexec.ActionMap

private meta def finalMap : Table
  | 1 => some ⟨1,0⟩
  | 2 => some ⟨2,0⟩
  | 3 => some ⟨3,1⟩
  | 4 => some ⟨4,0⟩
  | _ => none

-- Synthetic: the supplied action list and endpoint map are intentionally
-- different. The supplied list governs the partition, the map governs edges.
#eval show IO Unit from do
  let actions := [⟨0,-1⟩,⟨1,0⟩,⟨2,1⟩,⟨3,1⟩]
  let parents : Parents := fun tid => if tid == 1 then some 0 else none
  let po := [(1,2),(2,3),(3,2),(1,2),(4,2)]
  let deps : Deps := ⟨[(2,3)],[(1,2),(1,2),(4,2)],[(1,2),(2,1)]⟩
  let expected : Projected := ⟨[⟨1,0⟩,⟨2,1⟩,⟨3,1⟩],[⟨0,-1⟩],[(1,2),(1,2),(4,2)],
    [(2,3),(3,2)],⟨[],[(1,2),(1,2),(4,2)],[(1,2)]⟩⟩
  unless project finalMap parents (-1) actions po deps == some expected do
    throw (IO.userError "mk_preexec projection")
  unless (project finalMap parents (-1) actions po {deps with addr := [(0,3)]}).isNone do
    throw (IO.userError "missing map endpoint was silently filtered")
  let overwritten : Table := fun i => if i == 2 then some ⟨2,1⟩ else finalMap i
  unless (project overwritten parents (-1) actions po deps).any (fun p =>
      p.initial == expected.initial && p.ordinary == expected.ordinary &&
      p.po == [(2,3),(3,2)] && p.deps.addr == [(2,3)] && p.deps.data.isEmpty) do
    throw (IO.userError "projection used a stale map binding")
  let selfParent : Parents := fun tid => some tid
  unless (project finalMap selfParent (-1) actions po deps).any (fun p => p.asw == p.po) do
    throw (IO.userError "po and asw must use independent filters")
  -- Key aliases are not asserted of the pin; this isolates comparison on
  -- resolved row IDs rather than on the lookup keys.
  let aliasMap : Table := fun i => if i == 8 then finalMap 1 else finalMap i
  unless (project aliasMap parents (-1) actions po ⟨[],[],[(8,2)]⟩).any
      (fun p => p.deps.ctrl == [(1,2)]) do
    throw (IO.userError "dependency membership used unresolved keys")

-- Synthetic renaming of thread classes. Retain directed ordinary edges,
-- including duplicates, but not Create-to-Store or its reverse.
#eval show IO Unit from do
  let rows : List Row := [⟨0,-1⟩,⟨2,0⟩,⟨1,0⟩]
  let prod := [(2,1),(0,1),(1,2),(1,0),(2,1)]
  let candidate : Silmaril.Cerberus.Bmc.Preexec.SourceInput Unit :=
    ⟨rows.map (fun r => ⟨r.id,.pos,fun _ => true,"toy"⟩),23,
      (fun i => if i == 0 then 23 else 22),fun _ => none,prod,⟨[],[],[]⟩⟩
  let some actual := project (fun i => rows.find? (·.id == i)) (fun _ => none) (-1) rows prod ⟨[],[],[]⟩ |
    throw (IO.userError "renamed thread projection")
  unless actual.initial.map Row.id == candidate.build.initialActions.map (·.id) &&
      actual.ordinary.map Row.id == [2,1] && actual.ordinary.map Row.id == candidate.build.actions.map (·.id) &&
      actual.po == candidate.build.po && actual.po == [(2,1),(1,2),(2,1)] do
    throw (IO.userError "ordered partition or directed candidate filtering changed")

#eval show IO Unit from do
  let seed := Writes.install (fun _ => none) [⟨⟨1,-1⟩,false⟩,⟨⟨2,0⟩,false⟩]
  let some promoted := Writes.stepIds seed true [1] [2] | throw (IO.userError "strong rewrite")
  unless promoted 1 == some ⟨⟨1,-1⟩,true⟩ && promoted 2 == seed 2 do
    throw (IO.userError "promotion changed the primitive role or right entry")
  unless (Writes.stepIds seed false [1] [99]).isNone do
    throw (IO.userError "weak sequence skipped the right lookup")
  let noCache := fun _ => none
  let readReplay := Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.MapWrites.replay
  -- Malformed cross-scope reuse really replaces the old role. The scoped
  -- theorem excludes it; the lower-level map step does not hide it.
  unless (readReplay 0 noCache seed (.leaf 1 true)).any (fun m => Writes.roles m 1 == some ⟨1,0⟩) do
    throw (IO.userError "reader install did not overwrite its key")
  unless (readReplay 0 noCache seed (.join (.leaf 1 true) (.leaf 1 false))).isNone do
    throw (IO.userError "reader emission collision accepted")
