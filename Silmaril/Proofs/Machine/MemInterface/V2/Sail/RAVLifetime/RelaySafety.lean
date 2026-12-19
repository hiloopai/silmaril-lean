module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.RelayContracts
public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Native
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.RelayLegacy
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.RelayCurrent
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.RelayBridge
import Silmaril.SSA.Krishnaswami7f394f5c.Std.TotCl.Thms

/-! Apply the native non-atomic pool triple and the legacy byte ownership
certificate. The worker IDs are supplied by the scheduler. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Relay.Proofs
open Silmaril.X86.MemoryModel.Tso (Byte Execution xembed)
open _root_.SSA Designated.SC.Std NativeRunContracts Nom SepAlg
open RAV
variable {V : View} {g m : History} {b : Byte} {ds : List Byte}

theorem native (μ : Mode) (b : Byte) (ds : List Byte) :
    (validContract (sc (thr Nat)) (Relay.judgment μ b ds)).Valid :=
  valid_of_sem ((sem_iff _ _).2 (SSA.V7f394f5c.SC.Std.CDerOn.sound_std (Current.derived μ b ds)))

theorem no_faults (b : Byte) (ds : List Byte) (V : View) (g : History) :
    ¬ RPoolFaults (mach Nat) (target b ds, Views.init V) g :=
  let safe := ((safety_effects_iff _ _).1 (native .part b ds)).1
  (triple_of_native safe V emp g g ⟨⟨rfl, rfl⟩, cur_emp V⟩ (join_comm (join_emp g))).1

theorem returns {B : Finset Nat} {x : Val Nat}
    (go : RPoolExits (mach Nat) (target b ds, Views.init V) g B x m) :
    x = SchedulerRA.value (result b ds) := by
  have safe := ((safety_effects_iff _ _).1 (native .part b ds)).1
  obtain ⟨_, post⟩ := triple_of_native safe V emp g g ⟨⟨rfl, rfl⟩, cur_emp V⟩ (join_comm (join_emp g))
  obtain ⟨U, exit⟩ := go.exitsV
  obtain ⟨_, y, _, _, _, eq, _, _, _, _, _, ⟨⟨_, _, q, _, hq, _⟩, _⟩, _⟩ := post B x U m exit ∅
  have val : q.1.1 ∈ (isNum (.var .z) (result b ds).toNat).sat
      ((PUnit.unit, y) : (model Nat).env [Ty.base Std.SBase.val]) := hq.1
  rw [mem_isNum, val_var_z] at val
  obtain ⟨π, he, _⟩ := Res.mk_eq_mk.1 eq
  have h : π • x = Val.num (result b ds).toNat := (congrArg Prod.fst he).trans val.1
  cases x with
  | num _ => exact h
  | name _ => cases h

open LifetimeOwnership RaceUB
variable {h k : Alloc.Heap} {es : List Event}

private theorem owned (eq : SchedulerRA.agrees h.bytes (SSA.RAV.erase g)) :
    ∃ o, RangeOwnership.At 0 (entry b ds g h).site ((entry b ds g h).ledger.heap h.bytes).bytes o := by
  rw [mask]
  exact RangeOwnership.of_certified (Old.certified b ds (SSA.RAV.erase g)) eq

theorem backing_iff (eq : SchedulerRA.agrees h.bytes (SSA.RAV.erase g)) :
    (∃ q s, Execution (Offer 0) (entry b ds g h) es q ∧
      Execution Protocol.RAStep (Protocol.RAState.embed (RA.initial h.bytes)) (es.map Event.action) s ∧
      k = q.ledger.heap (RA.finalMem s.bytes)) ↔ Checked b ds g h es k := by
  obtain ⟨_, inv⟩ := owned (b := b) (ds := ds) eq
  constructor
  · rintro ⟨q, s, go, step, out⟩
    exact ⟨q, go, mask ds h ▸ (ra_iff_calls inv go).1 ⟨s, step, out⟩⟩
  · rintro ⟨q, go, calls⟩
    obtain ⟨s, step, out⟩ := (ra_iff_calls inv go).2 ((mask ds h).symm ▸ calls)
    exact ⟨q, s, go, step, out⟩

theorem drained_iff (eq : SchedulerRA.agrees h.bytes (SSA.RAV.erase g)) :
    (∃ q n, Execution (Offer 0) (entry b ds g h) es q ∧
      Execution Buffered (xembed h.bytes) es (xembed n) ∧ k = q.ledger.heap n) ↔
    Checked b ds g h es k := by
  obtain ⟨_, inv⟩ := owned (b := b) (ds := ds) eq
  constructor
  · rintro ⟨q, n, go, step, out⟩
    exact ⟨q, go, mask ds h ▸ (tso_iff_calls inv go).1 ⟨n, step, out⟩⟩
  · rintro ⟨q, go, calls⟩
    obtain ⟨n, step, out⟩ := (tso_iff_calls inv go).2 ((mask ds h).symm ▸ calls)
    exact ⟨q, n, go, step, out⟩

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Relay.Proofs
