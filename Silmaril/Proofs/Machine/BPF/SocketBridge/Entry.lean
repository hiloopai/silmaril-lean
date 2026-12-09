module

public import Silmaril.Proofs.Machine.BPF.SocketBridge.Body

/-! Read the four context bytes and replay the resulting whole-field event. -/

@[expose] public section
namespace Silmaril.Machine.BPF.SocketBridge.Proofs
open Extended
open Host (config socketFilter Code)

private theorem scalar_ok (n : UInt32) : Programs.FieldKind.u32.accepts (.scalar n.toUInt64) := by
  simp [Programs.FieldKind.accepts]; exact UInt32.toNat_lt n

theorem store_ok (n uid : UInt32) :
    Host.storeOK (Host.layout socketFilter.profile) (Programs.SocketFilter.initial n uid).ctx := by
  change (Programs.FieldKind.u32.accepts (.scalar n.toUInt64) && true && true) = true
  rw [scalar_ok]; rfl

def world (host : Programs.State UInt32) : World Unit :=
  Host.install socketFilter.profile host.ctx { shared := () }

private theorem load_length (host : Programs.State UInt32) (n : UInt32)
    (hlen : host.ctx 0 = some (.scalar n.toUInt64)) :
    (Host.initial socketFilter.profile host.ctx).world.memory.load .little true .w
      Host.contextPointer = .ok n.toUInt64.toBitVec := by
  let m := (Host.initial socketFilter.profile host.ctx).world.memory
  have bytesLen (i : Nat) (hi : i < 4) :
      (m (Host.contextPointer.toNat + i)).byte? = some (byteAt n.toUInt64.toBitVec i) := by
    have eq : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases eq with rfl | rfl | rfl | rfl
    all_goals
      change (match (host.ctx 0).bind Host.encodeValue with
        | none => Cell.unmapped
        | some w => .ro (byteAt w _)).byte? = _
      rw [hlen]; rfl
  have hr : readWord .little 4 (fun i => (m (Host.contextPointer.toNat + i)).byte?) =
      some n.toUInt64.toBitVec := by
    simp [readWord, show List.range 4 = [0,1,2,3] from rfl, bytesLen, -Nat.add_zero, lane, byteAt]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_setWidth]
    grind
  unfold Memory.load
  rw [show checkSpan true .w Host.contextPointer = .ok () by rfl, show bytes .w = 4 from rfl, hr]
  rfl

private theorem entry_step (q : Code) (host : Programs.State UInt32) (e : Classic.Env)
    (hlen : host.ctx 0 = some (.scalar (lengthWord e).toUInt64)) :
    step config (readLength :: q) (Host.oracle socketFilter host)
      (Host.initial socketFilter.profile host.ctx) =
      .next (shift (Translation.entry e (world host))) := by
  let s := Host.initial socketFilter.profile host.ctx
  change coreStep config (.load .w 1 1 0) s = _
  have ha : address s.regs 1 0 = .ok Host.contextPointer := rfl
  have hl : s.world.memory.load config.host config.aligned .w Host.contextPointer =
      .ok (lengthWord e).toUInt64.toBitVec := load_length host _ hlen
  simp only [coreStep, execCore, ha, hl, bind, Except.bind]
  change StepResult.next { s with pc := 1, regs := s.regs.put 1 (lengthWord e).toUInt64.toBitVec } = _
  have regs : s.regs.put 1 (lengthWord e).toUInt64.toBitVec =
      (Translation.entry e (world host)).regs := by
    funext r
    change (if r = 1 then _ else if r = 1 then _ else _) = if r = 1 then _ else _
    split <;> rfl
  rw [regs]
  rfl

private theorem entry_read (q : Code) (host : Programs.State UInt32) (e : Classic.Env)
    (hlen : host.ctx 0 = some (.scalar (lengthWord e).toUInt64)) :
    Host.advance? socketFilter (readLength :: q) (Host.initial socketFilter.profile host.ctx)
      (shift (Translation.entry e (world host))) host =
      some ([.read 0 4 (.scalar (lengthWord e).toUInt64)], host) := by
  let s := Host.initial socketFilter.profile host.ctx
  let t := shift (Translation.entry e (world host))
  let ev := Programs.Event.read 0 4 (.scalar (lengthWord e).toUInt64)
  have obs : Host.events? socketFilter host.ctx s t readLength = some [ev] := by
    change ((host.ctx 0).bind fun v => do
      let expected ← Host.encodeValue v
      guard (t.regs 1 == some expected)
      return [Programs.Event.read 0 4 v]) = _
    rw [hlen]
    change (guard (some (lengthWord e).toUInt64.toBitVec ==
      some (lengthWord e).toUInt64.toBitVec) >>= fun _ => some [ev]) = _
    simp [guard]
  have permit : socketFilter.profile.permits ev := scalar_ok (lengthWord e)
  have replay : Programs.replay? socketFilter.profile socketFilter.handle host [ev] = some host := by
    rw [Programs.replay?, permit]
    simp [Programs.effect?, ev, hlen, Programs.replay?]
  change ((Host.events? socketFilter host.ctx s t readLength).bind _) = _
  rw [obs]
  simp [replay, ev]

theorem enter (q : Code) (host : Programs.State UInt32) (e : Classic.Env) (fuel : Nat)
    (hlen : host.ctx 0 = some (.scalar (lengthWord e).toUInt64))
    (t : Host.VM) (v : ISA.Imm)
    (rest : Host.loop socketFilter (readLength :: q) fuel
      (shift (Translation.entry e (world host))) host =
        .ok ⟨t, host, [], v.setWidth 64, verdict v⟩) :
    Host.loop socketFilter (readLength :: q) (fuel + 1)
      (Host.initial socketFilter.profile host.ctx) host =
      .ok ⟨t, host, [.read 0 4 (.scalar (lengthWord e).toUInt64)], v.setWidth 64, verdict v⟩ := by
  rw [Host.loop, entry_step q host e hlen]
  simp only [entry_read q host e hlen, rest, List.append_nil]

end Silmaril.Machine.BPF.SocketBridge.Proofs
