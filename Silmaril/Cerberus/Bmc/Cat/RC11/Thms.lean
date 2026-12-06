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

/-- A read cannot take RF from a write after it in active `po`. -/
theorem ReadChecks.noFutureRf {η : Env n} (checks : ReadChecks η) {r w : Fin n}
    (ar : η.active r = true) (aw : η.active w = true)
    (po : η.rel .po r w = true) (rf : η.rel .rf w r = true) : False :=
  checks.noFutureRfProof ar aw po rf

/-- Coherence cannot reverse active program order between two writes. -/
theorem ReadChecks.noBackwardCo {η : Env n} (checks : ReadChecks η) {a b : Fin n}
    (aa : η.active a = true) (ab : η.active b = true)
    (wa : η.set .w a = true) (wb : η.set .w b = true)
    (po : η.rel .po a b = true) (co : η.rel .co b a = true) : False :=
  checks.noBackwardCoProof aa ab wa wb po co

/-- If a later write precedes the read, an RF source earlier in coherence
would give the forbidden `hb;fr` cycle (the read and write are distinct). -/
theorem ReadChecks.noStaleRf {η : Env n} (checks : ReadChecks η) {s w r : Fin n}
    (as : η.active s = true) (aw : η.active w = true) (ar : η.active r = true)
    (ws : η.set .w s = true) (ww : η.set .w w = true) (rr : η.set .r r = true)
    (po : η.rel .po w r = true) (rf : η.rel .rf s r = true)
    (co : η.rel .co s w = true) (different : r ≠ w) : False :=
  checks.noStaleRfProof as aw ar ws ww rr po rf co different

end Silmaril.Cerberus.Bmc.Cat.RC11
