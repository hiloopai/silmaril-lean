module

public import Silmaril.Dwarf.Frame.Call.Defs
public import Silmaril.Dwarf.Frame.Encoding.Thms
import Silmaril.Proofs.Dwarf.Frame.Call

/-! # Linked unwind data and independent call evidence -/

public section
namespace Silmaril.Dwarf.Frame

/-- For a linked section, the checker agrees with prefix interpretation at the PC. -/
theorem DebugFrame.checkCall_iff (s : DebugFrame) (linked : s.Linked) (site : CallSite)
    (pc : Nat) (m : Machine) (eval : Evaluator) :
    s.checkCall site pc m eval = .ok () ↔ s.CorrectCall site pc m eval :=
  Silmaril.Proofs.Dwarf.Frame.check_call s linked site pc m eval

/-- Successful decoding and unique coverage are necessary as well as caller agreement. -/
theorem validateCall_iff (e : Wire.Endian) (bytes : ByteArray) (site : CallSite)
    (pc : Nat) (m : Machine) (legacy : Option Width) :
    validateCall e bytes site pc m legacy = .ok (.ok ()) ↔
      ∃ s, decodeFrame e bytes legacy = .ok s ∧ s.CorrectCall site pc m (scalarEvaluator e) :=
  Silmaril.Proofs.Dwarf.Frame.validate_call e bytes site pc m legacy

/-- Successful validation yields matching FDE and CIE byte witnesses and
recovery of the expected fall-through address, CFA and caller columns. -/
theorem validateCall_witness (e : Wire.Endian) (bytes : ByteArray) (site : CallSite)
    (pc : Nat) (m : Machine) (legacy : Option Width)
    (h : validateCall e bytes site pc m legacy = .ok (.ok ())) :
    site.InRange m.width ∧ ∃ items d, Decode.Spans e (.ofBytes bytes) items ∧
      Encoding.PairAt e legacy items d ∧ d.fde.start = site.target ∧
      d.fde.cie.returnReg = site.returnReg ∧ d.fde.CorrectAt pc m site.snapshot (scalarEvaluator e) :=
  Silmaril.Proofs.Dwarf.Frame.call_witness e bytes site pc m legacy h

end Silmaril.Dwarf.Frame
