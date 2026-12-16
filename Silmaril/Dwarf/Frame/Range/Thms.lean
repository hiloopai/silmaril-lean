module

public import Silmaril.Dwarf.Frame.Range.Defs
public import Silmaril.Dwarf.Frame.Call.Thms
public import Silmaril.Dwarf.Frame.Eh.Thms
import Silmaril.Proofs.Dwarf.Frame.Range

/-! # Whole-function coverage and unwind correctness -/

public section
namespace Silmaril.Dwarf.Frame

theorem DebugFrame.checkRange_iff (s : DebugFrame) (linked : s.Linked) (site : CallSite)
    (stop : Nat) (states : List Interval) (eval : Evaluator) :
    s.checkRange site stop states eval = .ok () ↔ s.CorrectRange site stop states eval :=
  Silmaril.Proofs.Dwarf.Frame.Range.range_iff s linked site stop states eval

/-- No PC in the supplied function extent escapes validation. -/
theorem DebugFrame.CorrectRange.at_pc {s : DebugFrame} {site : CallSite} {eval : Evaluator}
    {stop pc : Nat} {states : List Interval} (h : s.CorrectRange site stop states eval)
    (hl : site.target ≤ pc) (hu : pc < stop) :
    ∃ i ∈ states, i.lo ≤ pc ∧ pc < i.hi ∧ s.CorrectCall site pc i.machine eval :=
  Silmaril.Proofs.Dwarf.Frame.Range.at_pc h.2 hl hu

/-- Account for the ELF section bytes and recover the independent caller
throughout one complete FDE. -/
theorem Eh.validateRange_sound {src : Eh.Source} {site : CallSite} {stop : Nat}
    {states : List Interval} (h : Eh.validateRange src site stop states = .ok (.ok ())) :
    ∃ s, src.Describes s ∧ s.CorrectRange site stop states (scalarEvaluator .little) :=
  Silmaril.Proofs.Dwarf.Frame.Range.validate h

end Silmaril.Dwarf.Frame
