module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Observed.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Replay.Thms
import Silmaril.Proofs.Compiler.Core.GlobalBranch.ObservedPrefix

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded.Observed

open CoreAdapter Continuation ActionCache Producer Generic.GuardJoin.Occurrence Replay

variable {p : TypedProfile.FileProjection} {fuel n : Nat} (q : Selected p fuel)
  (a : EndOf q n) (b : Bool) (r : ReaderLog)

/-- An accepted reader partition has injective ID columns and ordered
coverage of the local producer, including the inactive arm. Guards here
are local replay bits. The packet test checks native term references separately. -/
theorem association (h : Match q a b r) :
    r.links.map Prod.fst = r.supplied ∧ r.supplied.Nodup ∧
    (r.links.map Prod.snd).Nodup ∧ (r.writes.map WriteRow.uid).Nodup ∧
    ((r.writes.map WriteRow.path).map pathCode).Nodup ∧
    ∃ out, produce q a b = some out ∧ r.localPo = some out.po ∧
      r.links.map Prod.snd = out.ids ∧
      out.actions = (front q).map (·,true) ++
        [(guardId q,true),(yesId q,b),(noId q,!b),(resultId q,true)] := by
  exact Proofs.association q a b r h

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded.Observed
