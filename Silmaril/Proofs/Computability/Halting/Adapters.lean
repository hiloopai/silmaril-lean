module

public import Silmaril.Computability.Halting.Defs
public import Silmaril.Logic.Halting.Catalogue.Thms

@[expose] public section

namespace Silmaril.Proofs.Computability.Halting

open Silmaril.Computability.Halting
open Silmaril.Logic.Halting.Catalogue
open Cslib (SKI)
open Nat.Partrec (Code)

theorem code_halts_iff (code : Code) (input : Nat) :
    (codePoint code input).Halts ↔ (code.eval input).Dom := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨⟨fuel, output⟩, h⟩
    exact ⟨output, Code.evaln_sound (Option.mem_def.mpr h)⟩
  · rintro ⟨output, h⟩
    obtain ⟨fuel, hw⟩ := Code.evaln_complete.mp h
    exact ⟨(fuel, output), Option.mem_def.mp hw⟩

theorem code_haltsWithin_iff (code : Code) (input bound : Nat) :
    (codePoint code input).HaltsWithin bound ↔ ∃ output, code.evaln bound input = some output := by
  constructor
  · rintro ⟨⟨⟨fuel, output⟩, h, hbound⟩⟩
    exact ⟨output, Option.mem_def.mp (Code.evaln_mono hbound (Option.mem_def.mpr h))⟩
  · rintro ⟨output, h⟩
    exact ⟨⟨(bound, output), h, Nat.le_refl bound⟩⟩

theorem encoded_sameBounds (code : Code) (input : Nat) :
    (numericPoint code.encodeCode input).SameBounds (codePoint code input) := by
  have decodes : Code.ofNatCode code.encodeCode = code := Denumerable.ofNat_encode code
  have same (n b : Nat) :
      (numericPoint n input).HaltsWithin b ↔ (codePoint (Code.ofNatCode n) input).HaltsWithin b :=
    ⟨fun ⟨⟨w, h, hw⟩⟩ => ⟨⟨w, h, hw⟩⟩, fun ⟨⟨w, h, hw⟩⟩ => ⟨⟨w, h, hw⟩⟩⟩
  intro bound
  simpa only [decodes] using same code.encodeCode bound

private theorem church_reduces (n : Nat) :
    Relation.ReflTransGen SKI.Red (SKI.Church n .I .K) .K := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact (SKI.MRed.I (SKI.Church n .I .K)).trans ih

theorem codeToSKI_implies (code : Code) (input : Nat) :
    (codePoint code input).Implies (skiPoint (codeToSKI code input)) := by
  intro h
  obtain ⟨output, hout⟩ := Part.dom_iff_mem.mp ((code_halts_iff code input).mp h)
  have hresult := code.toSKI_correct input (SKI.toChurch input) (SKI.toChurch_correct input) output hout
  obtain ⟨steps, hsteps⟩ := ((hresult .I .K).trans (church_reduces output)).relatesInSteps
  exact ⟨(.K, steps), hsteps, trivial⟩

theorem urm_halts_iff (program : Cslib.URM.Program) (input : List Nat) :
    (urmPoint program input).Halts ↔ Cslib.URM.Halts program input := by
  constructor
  · rintro ⟨⟨final, _⟩, trace, done⟩
    exact ⟨final, trace.reflTransGen, done⟩
  · rintro ⟨final, trace, done⟩
    obtain ⟨n, hn⟩ := trace.relatesInSteps
    exact ⟨(final, n), hn, done⟩

end Silmaril.Proofs.Computability.Halting
