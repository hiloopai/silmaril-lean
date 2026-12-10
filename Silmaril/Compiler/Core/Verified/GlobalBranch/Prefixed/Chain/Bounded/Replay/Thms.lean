module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Replay.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Thms
import Silmaril.Proofs.Compiler.Core.GlobalBranch.BoundedReplay

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded.Replay

open CoreAdapter Continuation ActionCache Producer Generic.GuardJoin.Occurrence
open Core Core.Dynamics Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel n : Nat} (q : Selected p fuel) (a : EndOf q n)

/-- Injective local leaf IDs in typed and erased scan order, including both arms. -/
theorem inventory (a : EndOf q n) :
    (q.body.rows.map Prod.fst).map leaf =
      front q ++ [guardId q,yesId q,noId q,resultId q] ∧
    (front q ++ [guardId q,yesId q,noId q,resultId q]).Nodup :=
  Proofs.inventory q a

/-- Reassemble the checked local cuts through the full cache replay.
The guard changes only the two activity bits, including when store values coincide. -/
theorem exact_replay (b : Bool) (h : Checks q a b) :
    ∃ out, produce q a b = some out ∧
      out.actions = (front q).map (·,true) ++
        [(guardId q,true),(yesId q,b),(noId q,!b),(resultId q,true)] ∧
      out.po = prefixPo (front q) [guardId q,yesId q,noId q,resultId q] ++
        [(noId q,resultId q),(yesId q,resultId q),(guardId q,resultId q),
         (guardId q,noId q),(guardId q,yesId q)] :=
  Proofs.exact_replay q a b h

/-- The entire postorder visit sequence is independent of the evaluated condition. -/
theorem stable_visits (b b' : Bool) (m : Nat) (path : Path) (body : Body) :
    visits (scope q a b) m path body = visits (scope q a b') m path body :=
  Proofs.stable_visits q a b b' m path body

/-- The actual cache writes use these visit UIDs once each, in order. -/
theorem writes (b : Bool) {log : Table}
    (hd : derive (scope q a b) (walkFuel q n) [] q.source = some log) :
    ∃ vs, visits (scope q a false) (walkFuel q n) [] q.source = some vs ∧
      log.map Prod.fst = vs.map (fun v => pathCode v.path) ∧ (log.map Prod.fst).Nodup :=
  Proofs.writes q a b hd

/-- Read the guard operand from the reached footprint and check the signed
comparison at the source site. This stops before the operational guard load. -/
theorem at_entry {file : Program} {seed : Mem.Concrete.State} {base : Env}
    (slot : Initializer.SlotRun p.global file seed base) (labels : Labels)
    (h : Checks q a (decision q)) :
    ∃ mid out, MemoryTrace.Run file labels (q.entry base slot.id slot.addr slot.memory)
      (List.replicate q.body.spine.stores.length "Store")
      ⟨.effectExpr q.body.spine.readerRaw (slotEnv p base slot.id slot.addr),q.stack,mid⟩ ∧
      Mem.Concrete.InitializedInt.Holds mid slot.id slot.addr (q.body.spine.last p.global.shape.literal) ∧
      (∃ site, GuardValue.checkedSite q.body.spine.readerPath q.body.spine.reader = some site ∧
        site.val.value (-2147483648) 2147483647 (.specified (q.body.spine.last p.global.shape.literal)) =
          some (decision q)) ∧
      produce q a (decision q) = some out ∧
      let b := decide (q.body.spine.last p.global.shape.literal = q.body.spine.reader.compare)
      out.actions = (front q).map (·,true) ++
        [(guardId q,true),(yesId q,b),(noId q,!b),(resultId q,true)] :=
  Proofs.at_entry q a slot labels h

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded.Replay
