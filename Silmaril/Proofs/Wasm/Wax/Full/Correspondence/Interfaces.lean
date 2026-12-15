module

public import Silmaril.Wasm.Wax.Full.Correspondence.Interfaces.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Sections.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Correspondence

open Silmaril.Wasm.Wax.Full.Correspondence
open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Binary.Core

variable {p : Profile}

private theorem production_iff {c a} : production c = some a ↔ Convert.decompile c = .ok a := by
  unfold production
  cases Convert.decompile c <;> simp [Except.toOption]

theorem bytes {b a} (r : Reverse p production) :
    Convert.decompileBytes b = .ok a ↔ ∃ c,
      Encodes b.data.toList c ∧ WithinLocalsLimit c ∧ p.image c ∧ production c = some a := by
  rw [Sections.decompileBytes_iff]
  constructor
  · rintro ⟨c, g, l, h⟩
    have d := production_iff.mpr (Sections.decompile_iff.mpr h)
    exact ⟨c, g, l, ⟨a, r.sound d⟩, d⟩
  · rintro ⟨c, g, l, _, d⟩
    exact ⟨c, g, l, Sections.decompile_iff.mp (production_iff.mp d)⟩

theorem necessary {c} (r : Reverse p production) (h : p.image c) :
    Sections.Layout c := by
  obtain ⟨a, ha⟩ := r.complete h
  exact (Sections.admissible_iff.mp ⟨a, production_iff.mp ha⟩).1

open Silmaril.Wasm.Wax.Full in
theorem text_section {o g p read a c} (f : Forward o p) (k : KernelExact o p)
    (r : Reverse p read) (h : Printable g o p read) (e : p.emit a c) :
    ∃ d s b, read c = some d ∧ Render.render d = .ok s ∧
      frontEndString o s = .ok b ∧ frontEnd o s.toUTF8 = .ok b ∧
      p.same a b ∧ Projects o b c := by
  have aOk := (f.adequate a).mpr ⟨c, e⟩
  obtain ⟨d, hd⟩ := r.complete ⟨a, aOk, e⟩
  obtain ⟨s, raw, b, hs, _, _, _, _, hb, bOk, _, bc⟩ := h hd
  exact ⟨d, s, b, hd, hs, hb, hb, (k aOk bOk).mpr ⟨c, f.complete e, bc⟩, bc⟩

end Silmaril.Proofs.Wasm.Wax.Full.Correspondence
