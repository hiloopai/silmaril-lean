module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Observed.Defs
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Replay.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded.Observed.Proofs

open CoreAdapter Continuation ActionCache Producer Generic.GuardJoin.Occurrence Replay

variable {p : TypedProfile.FileProjection} {fuel n : Nat} (q : Selected p fuel)
  (a : EndOf q n) (b : Bool) (r : ReaderLog)

theorem association (h : Match q a b r) :
    r.links.map Prod.fst = r.supplied ∧ r.supplied.Nodup ∧
    (r.links.map Prod.snd).Nodup ∧ (r.writes.map WriteRow.uid).Nodup ∧
    ((r.writes.map WriteRow.path).map pathCode).Nodup ∧
    ∃ out, produce q a b = some out ∧ r.localPo = some out.po ∧
      r.links.map Prod.snd = out.ids ∧
      out.actions = (front q).map (·,true) ++
        [(guardId q,true),(yesId q,b),(noId q,!b),(resultId q,true)] := by
  have ids : r.links.map Prod.snd = front q ++ [guardId q,yesId q,noId q,resultId q] := by
    rw [← (inventory q a).1, ← h.sites]
    simp [ReaderLog.links,Function.comp_def]
  obtain ⟨vs,hv,hp⟩ := h.paths
  obtain ⟨log,hl,_⟩ := h.cache
  obtain ⟨ws,hw,he,hn⟩ := writes q a b hl
  rw [stable_visits q a b false] at hv
  have eq := Option.some.inj (hv.symm.trans hw)
  subst ws
  rw [he] at hn
  change (vs.map (pathCode ∘ Visit.path)).Nodup at hn
  rw [← List.map_map, hp] at hn
  obtain ⟨out,ho,ha,_⟩ := exact_replay q a b h.structural
  obtain ⟨other,ho',hp'⟩ := h.order
  have same := Option.some.inj (ho.symm.trans ho')
  subst other
  refine ⟨?_,h.unique,ids.symm ▸ (inventory q a).2,h.fresh,hn,out,ho,hp',?_,ha⟩
  · simpa [ReaderLog.links,Function.comp_def] using h.rows
  · simp [ids,Output.ids,ha,Function.comp_def]

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded.Observed.Proofs
