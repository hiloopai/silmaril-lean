module

public import Silmaril.Cerberus.Bmc.InitializedLifetime.Carrier.Defs
public import Silmaril.Cerberus.Bmc.InitializedLifetime.Thms
import Silmaril.Cerberus.Bmc.Cat.Closure.Thms

public section

namespace Silmaril.Cerberus.Bmc.InitializedLifetime.Carrier

open Core Core.Dynamics Preexec PreexecCat GlobalScalarInit

variable {σ : Type} {pre : Preexecution σ}

/-- Inventory membership is independent of the guards, equality of the
endpoints, and the later `hb` and provenance tests. -/
theorem mem_candidates (src : Source pre) (a k : Vertex pre) :
    (a, k) ∈ candidates src ↔ isHead src a = true ∧ isKill src k = true := by
  simp [candidates, List.mem_flatMap, List.mem_map, and_assoc, and_left_comm, and_comm]

theorem checkLoadPair_eq_some_iff {file : TypedFile} {conversion fn : Sym} {o : Observations} {ambient : Env}
    (src : Source pre) (v : σ) (hb : Cat.Matrix (ids pre).length)
    (p : BodyRead.Prepared file conversion fn o ambient) (a k : Vertex pre)
    (killEnv : Env) (killOperand : Sym) (b : Bool) :
    checkLoadPair src v hb p a k killEnv killOperand = some b ↔
      (a, k) ∈ candidates src ∧ actionId pre a = p.id ∧ (src.event a).form = .load .na ∧
        checkPair p (facts pre v hb a k) killEnv killOperand = some b := by
  rw [mem_candidates]
  unfold checkLoadPair
  split <;> simp_all [and_assoc]

end Silmaril.Cerberus.Bmc.InitializedLifetime.Carrier
