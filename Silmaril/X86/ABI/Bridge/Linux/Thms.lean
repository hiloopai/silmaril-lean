module

public import Silmaril.X86.ABI.Bridge.Linux.Defs
public import Silmaril.X86.ABI.Bridge.Thms
public import Silmaril.X86.ABI.Linux.Contract.Thms
import Silmaril.Proofs.X86.ABI.Bridge.Linux.Laws

/-! Lossless packet codecs and Linux's potentially lossy signature projections. -/

@[expose] public section
namespace Silmaril.X86.ABI.Linux.Bridge

open Registers (selected)
open Silmaril.Machine.ArchFragment (Bijection SimplyRepresented TotalParse TotalRepr)

@[simp] theorem unpack_selected (e : Entry) (st : State) :
    unpack e (selected (packet_core e) st) = observe e st := rfl

@[simp] theorem unpack_pack (e : Entry) (raw : RawEntry) : unpack e (pack e raw) = raw :=
  observe_install e raw _

@[simp] theorem pack_unpack (e : Entry) (rs : Packet e) : pack e (unpack e rs) = rs :=
  Silmaril.Proofs.X86.ABI.Bridge.Linux.unpack_injective e (unpack_pack e (unpack e rs))

instance (e : Entry) : Bijection RawEntry (Packet e) :=
  ⟨⟨pack e, unpack e, unpack_pack e, pack_unpack e⟩⟩

/-- Transport the exact one-word codec to its singleton named selection. -/
instance : Bijection Word Result :=
  letI : Bijection Word (Word × Unit) :=
    ⟨⟨fun w => (w, ()), Prod.fst, fun _ => rfl, fun _ => rfl⟩⟩
  Bijection.on (Ty := Word) (Regs := Word × Unit)
    (Silmaril.Machine.ArchFragment.Registers.tupleEquiv Registers.Register.Value [.rax] (by decide))

theorem raw_iff (e : Entry) (st : State) (raw : RawEntry) :
    SimplyRepresented.Rel raw (selected (packet_core e) st) ↔ observe e st = raw :=
  (TotalParse.parse_iff _ _).symm

theorem dispatch_selected (e : Entry) (st : State) :
    dispatch e (TotalParse.parse (selected (packet_core e) st)) = dispatch e (observe e st) := rfl

theorem selector_eax (e : Entry) (st : State) :
    (unpack e (selected (packet_core e) st)).eax =
      Registers.read .core st ⟨.eax, rfl⟩ := rfl

theorem args_iff (s : Signature) (st : State) (k : Limits) (x : Arguments s) :
    SimplyRepresented.Rel x (selected (packet_core s.mode.entry) st) ↔
      Contract.bare.pre s st k x := by
  change parseArgs s _ = some x ↔ _
  by_cases h : select s.mode.entry (observe s.mode.entry st).eax = some s <;>
    simp [parseArgs, Contract.bare_pre_iff, Contract.selector, h]

theorem result_iff (s : Signature) (b a : State) (k : Limits) (x : Arguments s) (y : ReturnValue s) :
    SimplyRepresented.Rel y (selected result_core a) ↔ Contract.bare.post s b k x a y := Iff.rfl

/-- Both boundaries are transported by the generic codec relation. -/
def onSelections (e : Entry) : ABI.Contract Signature (Packet e) Result Contract.width :=
  (packets e).viaCodec (Packet e) Result

theorem packets_holds (s : Signature) (b a : State) (k : Limits)
    (x : Arguments s) (y : ReturnValue s) :
    (packets s.mode.entry).Holds s (observe s.mode.entry b) k x (a.read .rax) y ↔
      Contract.bare.Holds s b k x a y := by
  simp [ABI.Contract.Holds, packets, Contract.bare_pre_iff, Contract.bare_post_iff, Contract.selector]

theorem selections_iff (s : Signature) (b a : State) (x : Arguments s) (y : ReturnValue s) :
    (onSelections s.mode.entry).Relates s (selected (packet_core s.mode.entry) b) x
      (selected result_core a) y ↔ Contract.bare.Relates s b x a y := by
  refine ((packets s.mode.entry).viaCodec_totalParse s _ x _ y).trans ?_
  exact exists_congr fun k => packets_holds s b a k x y

theorem full_selections {s : Signature} {b a : MState} {k : Limits}
    {x : Precondition s} {y : Postcondition s} (h : Contract.full.Holds s b k x a y) :
    (onSelections s.mode.entry).Relates s (selected (packet_core s.mode.entry) b.core)
      x.args (selected result_core a.core) y.result :=
  (selections_iff s b.core a.core x.args y.result).mpr ⟨k, Contract.forget_holds h⟩

/-- The low operand bits in the shared value query. Unused slots have no query range. -/
def operand (s : Signature) (i : Slot) : RegRange Contract.width :=
  ⟨s.mode.entry.reg i, ⟨0, s.width i, by
    exact ⟨show 0 < 64 by decide, by simpa using (width_le s i).trans (regBits_le s.mode)⟩⟩⟩

theorem operand_mem (s : Signature) (i : Slot) (h : s.width i ≠ 0) :
    operand s i ∈ (Contract.inputRegs s ⟨.operand i, .read, .value⟩).known := by
  have hw := (width_le s i).trans (regBits_le s.mode)
  simp [Contract.inputRegs, Contract.lowBits, h, RegRange.mk?, Span.mk?, hw,
    Ranges.ofOption, Ranges.exact, operand]

theorem operand_get {s : Signature} {st : State} {k : Limits} {x : Arguments s}
    (h : Contract.bare.pre s st k x) (i : Slot) (used : s.width i ≠ 0) :
    (Bank.gprs.observe (Contract.bare.inputs s k x ⟨.operand i, .read, .value⟩) st).get
      (operand s i) (operand_mem s i used) = x.get i := by
  change (st.read (s.mode.entry.reg i)).extractLsb' 0 (s.width i) = x.get i
  simpa [← BitVec.setWidth_ushiftRight_eq_extractLsb] using Contract.operand_read h i

end Silmaril.X86.ABI.Linux.Bridge
