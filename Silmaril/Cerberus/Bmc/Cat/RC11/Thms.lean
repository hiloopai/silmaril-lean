module

public import Silmaril.Cerberus.Bmc.Cat.RC11.Defs
import Silmaril.Proofs.Cerberus.Bmc.Cat.RC11.ReadChecks

@[expose] public section

namespace Silmaril.Cerberus.Bmc.Cat.RC11

variable {n : Nat}

/-- Project both obligations from the real CAT check list, not a separate CAT
program or an assumed relation graph. -/
theorem readChecks (η : Env n) {bs : List Bool}
    (run : program.evalChecks η = .ok bs) (accepted : bs.all id = true) : ReadChecks η :=
  readChecksProof η run accepted

/-! The pinned program's two diagnostic outputs are the raw address and data
relations. This records the report fields independently of ordinary checks. -/
theorem run_outputs (η : Env n) (r : Report n) (h : program.run η = .ok r) :
    r.outputs = [(.prim .addr, η.observe (η.baseRel .addr)),
      (.prim .data, η.observe (η.baseRel .data))] := by
  have outputs := congrArg (Except.map (fun v : Report n => v.outputs)) h
  change Except.ok [(.prim .addr, η.observe (η.baseRel .addr)),
      (.prim .data, η.observe (η.baseRel .data))] = .ok r.outputs at outputs
  exact (Except.ok.inj outputs).symm

/-- A read cannot take RF from a write after it in active `po`. -/
theorem ReadChecks.noFutureRf {η : Env n} (checks : ReadChecks η) {r w : Fin n}
    (ar : η.active r = true) (aw : η.active w = true)
    (po : η.rel .po r w = true) (rf : η.rel .rf w r = true) : False :=
  checks.noFutureRfSbProof ar aw (sb_from_po η ar aw po) rf

/-- Coherence cannot reverse active program order between two writes. -/
theorem ReadChecks.noBackwardCo {η : Env n} (checks : ReadChecks η) {a b : Fin n}
    (aa : η.active a = true) (ab : η.active b = true)
    (wa : η.set .w a = true) (wb : η.set .w b = true)
    (po : η.rel .po a b = true) (co : η.rel .co b a = true) : False :=
  checks.noBackwardCoSbProof aa ab wa wb (sb_from_po η aa ab po) co

/-- If a later write precedes the read, an RF source earlier in coherence
would give the forbidden `hb;fr` cycle (the read and write are distinct). -/
theorem ReadChecks.noStaleRf {η : Env n} (checks : ReadChecks η) {s w r : Fin n}
    (as : η.active s = true) (aw : η.active w = true) (ar : η.active r = true)
    (ws : η.set .w s = true) (ww : η.set .w w = true) (rr : η.set .r r = true)
    (po : η.rel .po w r = true) (rf : η.rel .rf s r = true)
    (co : η.rel .co s w = true) (different : r ≠ w) : False :=
  checks.noStaleRfSbProof as aw ar ws ww rr (sb_from_po η aw ar po) rf co different

/-- The actual local CAT `sb` includes `po` and the initial-to-ordinary
memory edges, even when the latter do not occur in projected `po`. -/
theorem sbOfPo (η : Env n) {a b : Fin n}
    (aa : η.active a = true) (ab : η.active b = true) (po : η.rel .po a b = true) :
    (matrix η "sb").Holds a b := sb_from_po η aa ab po

theorem sbOfInitial (η : Env n) {a b : Fin n}
    (aa : η.active a = true) (ab : η.active b = true) (initial : η.set .i a = true)
    (ordinary : η.set .i b = false) (mem : η.set .r b = true ∨ η.set .w b = true) :
    (matrix η "sb").Holds a b := sb_from_initial η aa ab initial ordinary mem

theorem ReadChecks.noFutureRfSb {η : Env n} (checks : ReadChecks η) {r w : Fin n}
    (ar : η.active r = true) (aw : η.active w = true)
    (sb : (matrix η "sb").Holds r w) (rf : η.rel .rf w r = true) : False :=
  checks.noFutureRfSbProof ar aw sb rf

theorem ReadChecks.noBackwardCoSb {η : Env n} (checks : ReadChecks η) {a b : Fin n}
    (aa : η.active a = true) (ab : η.active b = true)
    (wa : η.set .w a = true) (wb : η.set .w b = true)
    (sb : (matrix η "sb").Holds a b) (co : η.rel .co b a = true) : False :=
  checks.noBackwardCoSbProof aa ab wa wb sb co

theorem ReadChecks.noStaleRfSb {η : Env n} (checks : ReadChecks η) {s w r : Fin n}
    (as : η.active s = true) (aw : η.active w = true) (ar : η.active r = true)
    (ws : η.set .w s = true) (ww : η.set .w w = true) (rr : η.set .r r = true)
    (sb : (matrix η "sb").Holds w r) (rf : η.rel .rf s r = true)
    (co : η.rel .co s w = true) (different : r ≠ w) : False :=
  checks.noStaleRfSbProof as aw ar ws ww rr sb rf co different

end Silmaril.Cerberus.Bmc.Cat.RC11
