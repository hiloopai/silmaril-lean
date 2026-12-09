module

public import Silmaril.Machine.BPF.SocketBridge.Defs
import Silmaril.Proofs.Machine.BPF.SocketBridge.Correctness
import Silmaril.Proofs.Machine.BPF.SocketBridge.Entry

/-! Exact compiler domain, wire encoding and agreement with the classic socket verdict. -/

public section
namespace Silmaril.Machine.BPF.SocketBridge
open Host (config socketFilter Code)
open ISA.Extended (toBytes wellFormed)
variable {p : List ISA.Classic.Insn} {q : Code}

theorem compile_iff :
    compile p = some q ↔ Classic.verify p.toArray = true ∧
      p.any Translation.usesPacket = false ∧ q = readLength :: Translation.emit p :=
  Proofs.compile_iff

/-- The suffix is byte-for-byte identical, including relative branch displacements. -/
theorem prefix_bytes (q : Code) :
    toBytes config.host (readLength :: q) =
      [0x61, 0x11, 0, 0, 0, 0, 0, 0] ++ toBytes config.host q := rfl

/-- Structural encoding works even with all optional ISA families disabled. -/
theorem well_formed (hc : compile p = some q) (pr : ISA.Extended.Profile)
    (f : ISA.Extended.Features) : q.all (wellFormed pr f) :=
  Proofs.well_formed hc pr f

theorem compileBytes_iff {src : ISA.Endian} {bs out : List ISA.Byte} :
    compileBytes src bs = some out ↔ ∃ p q, ISA.Classic.fromBytes src bs = some p ∧
      compile p = some q ∧ toBytes config.host q = out := by
  simp [compileBytes, Option.bind_eq_some_iff]

/-- Any well-formed socket store with a matching length suffices. Other fields are untouched. -/
theorem compile_correct (hc : compile p = some q) (e : Classic.Env)
    (host : Programs.State UInt32) (hs : Host.storeOK (Host.layout socketFilter.profile) host.ctx)
    (hlen : host.ctx 0 = some (.scalar (lengthWord e).toUInt64))
    (fuel : Nat) (enough : budget p.length ≤ fuel) :
    Agrees p (toBytes config.host q) e host fuel :=
  Proofs.compile_correct hc e host hs hlen fuel enough

theorem compile_correct_initial (hc : compile p = some q) (e : Classic.Env) (uid : UInt32)
    (fuel : Nat) (enough : budget p.length ≤ fuel) :
    Agrees p (toBytes config.host q) e (Programs.SocketFilter.initial (lengthWord e) uid) fuel :=
  compile_correct hc e _ (Proofs.store_ok _ uid) rfl fuel enough

/-- Every successful byte translation passes the classic checker and runs on Host.socketFilter. -/
theorem runBytes_correct {src : ISA.Endian} {bs out : List ISA.Byte}
    (hb : compileBytes src bs = some out) :
    ∃ p q, ISA.Classic.fromBytes src bs = some p ∧ Classic.checkBytes src bs = some p.toArray ∧
      compile p = some q ∧ ISA.Extended.fromBytes config.host .linux618 Host.features out = some q ∧
      ∀ (e : Classic.Env) (uid : UInt32) (fuel : Nat), budget p.length ≤ fuel →
        Agrees p out e (Programs.SocketFilter.initial (lengthWord e) uid) fuel :=
  Proofs.runBytes_correct hb

end Silmaril.Machine.BPF.SocketBridge
