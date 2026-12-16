module

public import Silmaril.Dwarf.Frame.Call.Defs
import Silmaril.Dwarf.Frame.Encoding.Thms

public section
namespace Silmaril.Proofs.Dwarf.Frame

open Silmaril.Dwarf Silmaril.Dwarf.Frame

theorem check_call (s : DebugFrame) (linked : s.Linked) (site : CallSite)
    (pc : Nat) (m : Machine) (eval : Evaluator) :
    s.checkCall site pc m eval = .ok () ↔ s.CorrectCall site pc m eval := by
  unfold DebugFrame.checkCall DebugFrame.CorrectCall
  by_cases extent : site.InRange m.width
  · simp only [extent, ↓reduceIte, true_and]
    cases covering : s.covering pc with
    | nil => simp
    | cons d rest =>
      cases rest with
      | cons _ _ => simp
      | nil =>
        have hm : d ∈ s.covering pc := by simp [covering]
        have compiled := (linked d (List.mem_filter.mp hm).1).2
        by_cases target : d.fde.start = site.target
        · by_cases column : d.fde.cie.returnReg = site.returnReg
          · simp [target, column, ← d.fde.validateAt_iff d.table compiled]
            cases validateAt d.table pc m site.snapshot eval <;> simp [Except.mapError]
          · simp [target, column]
        · simp [target]
  · simp [extent]

theorem validate_call (e : Wire.Endian) (bytes : ByteArray) (site : CallSite)
    (pc : Nat) (m : Machine) (legacy : Option Width) :
    validateCall e bytes site pc m legacy = .ok (.ok ()) ↔
      ∃ s, decodeFrame e bytes legacy = .ok s ∧ s.CorrectCall site pc m (scalarEvaluator e) := by
  unfold validateCall
  cases h : decodeFrame e bytes legacy with
  | error err => simp [Except.map]
  | ok s =>
    simpa [Except.map] using check_call s (decodeFrame_linked _ _ _ h) site pc m (scalarEvaluator e)

theorem call_witness (e : Wire.Endian) (bytes : ByteArray) (site : CallSite)
    (pc : Nat) (m : Machine) (legacy : Option Width)
    (h : validateCall e bytes site pc m legacy = .ok (.ok ())) :
    site.InRange m.width ∧ ∃ items d, Decode.Spans e (.ofBytes bytes) items ∧
      Encoding.PairAt e legacy items d ∧ d.fde.start = site.target ∧
      d.fde.cie.returnReg = site.returnReg ∧ d.fde.CorrectAt pc m site.snapshot (scalarEvaluator e) := by
  obtain ⟨s, decoded, extent, d, covering, ok⟩ := (validate_call ..).mp h
  obtain ⟨items, spans, _, pairs⟩ := Encoding.origins _ _ _ _ decoded
  have mem : d ∈ s.covering pc := by simp [covering]
  exact ⟨extent, items, d, spans, pairs d (List.mem_filter.mp mem).1, ok⟩

end Silmaril.Proofs.Dwarf.Frame
