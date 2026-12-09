module

public import Silmaril.Machine.BPF.SocketBridge.Defs
import Silmaril.Proofs.Machine.BPF.SocketBridge.Entry
import Silmaril.Machine.BPF.Classic.Thms
import Silmaril.Machine.BPF.Host.Thms
import Silmaril.Machine.BPF.ISA.Thms
import Silmaril.Machine.BPF.Translation.Thms

public section
namespace Silmaril.Machine.BPF.SocketBridge.Proofs
open Host (config socketFilter Code)
open ISA.Extended (toBytes wellFormed)
variable {p : List ISA.Classic.Insn} {q : Code}

private theorem supported (hn : p.any Translation.usesPacket = false) :
    p.all Translation.supported := by
  apply List.all_eq_true.mpr
  intro i hi
  have h := List.any_eq_false.mp hn i hi
  cases i <;> first | rfl | contradiction

theorem compile_iff :
    compile p = some q ↔ Classic.verify p.toArray = true ∧
      p.any Translation.usesPacket = false ∧ q = readLength :: Translation.emit p := by
  cases h : p.any Translation.usesPacket with
  | true => simp [compile, h]
  | false =>
    simp [compile, h, Translation.compile, Translation.accepts, supported h]
    exact fun _ => eq_comm

theorem well_formed (hc : compile p = some q) (pr : ISA.Extended.Profile)
    (f : ISA.Extended.Features) : q.all (wellFormed pr f) := by
  obtain ⟨_, hn, rfl⟩ := compile_iff.mp hc
  have hw := Translation.emit_wellFormed p pr f (by simp [hn])
  have h : wellFormed pr f readLength := by cases pr <;> rfl
  simp [hw, h]

theorem compile_correct (hc : compile p = some q) (e : Classic.Env)
    (host : Programs.State UInt32) (hs : Host.storeOK (Host.layout socketFilter.profile) host.ctx)
    (hlen : host.ctx 0 = some (.scalar (lengthWord e).toUInt64))
    (fuel : Nat) (enough : budget p.length ≤ fuel) :
    Agrees p (toBytes config.host q) e host fuel := by
  have wf := well_formed hc .linux618 Host.features
  obtain ⟨hv, hn, rfl⟩ := compile_iff.mp hc
  have compiled : Translation.compile p = some (Translation.emit p : Code) := by
    simp [Translation.compile, Translation.accepts, hv, supported hn]
  have profile : Translation.PacketProfile p e := by
    intro size k hi
    exact False.elim (List.any_eq_false.mp hn _ hi rfl)
  cases fuel with
  | zero => simp [budget] at enough
  | succ n =>
    obtain ⟨h, src, vm⟩ := Translation.compile_correct compiled e profile config
      Extended.noCalls (world host) n (Nat.le_of_succ_le_succ enough)
    obtain ⟨t, done⟩ := body p hn hv e (world host) host h.value n vm
    have obs := enter _ host e n hlen t h.value done
    have layout : Host.layoutOK (Host.layout socketFilter.profile) := by decide
    unfold Agrees
    rw [Host.runBytes_encode _ _ _ _ wf]
    simp only [Host.run, wf, layout, hs, Bool.and_self, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, obs]
    exact ⟨h, _, src, rfl, rfl, rfl, rfl, rfl⟩

theorem runBytes_correct {src : ISA.Endian} {bs out : List ISA.Byte}
    (hb : compileBytes src bs = some out) :
    ∃ p q, ISA.Classic.fromBytes src bs = some p ∧ Classic.checkBytes src bs = some p.toArray ∧
      compile p = some q ∧ ISA.Extended.fromBytes config.host .linux618 Host.features out = some q ∧
      ∀ (e : Classic.Env) (uid : UInt32) (fuel : Nat), budget p.length ≤ fuel →
        Agrees p out e (Programs.SocketFilter.initial (lengthWord e) uid) fuel := by
  simp [compileBytes, Option.bind_eq_some_iff] at hb
  obtain ⟨p, hin, q, hc, rfl⟩ := hb
  have check : Classic.checkBytes src bs = some p.toArray := by
    apply Classic.checkBytes_iff.mpr
    refine ⟨?_, (compile_iff.mp hc).1⟩
    rw [← (ISA.Classic.fromBytes_iff src bs p).mp hin]
    exact Translation.loose_bytes src p
  have decode := (ISA.Extended.fromBytes_iff config.host .linux618 Host.features _ q).mpr
    ⟨well_formed hc _ _, rfl⟩
  exact ⟨p, q, hin, check, hc, decode, fun e uid fuel hf =>
    compile_correct hc e _ (store_ok _ uid) rfl fuel hf⟩

end Silmaril.Machine.BPF.SocketBridge.Proofs
