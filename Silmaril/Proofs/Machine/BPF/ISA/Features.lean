module

public import Silmaril.Machine.BPF.ISA.Defs
import Silmaril.Proofs.Machine.BPF.ISA.Extended

public section
namespace Silmaril.Proofs.Machine.BPF.ISA.Extended
open Silmaril.Machine.BPF.ISA Silmaril.Machine.BPF.ISA.Extended

variable {H K : Type}

theorem disable_iff (i : Insn H K) (j : FeatureFree) :
    i.disable = some j ↔ i = .core j.val := by
  cases i with
  | core c =>
    simp only [Insn.disable, Insn.core.injEq]
    split
    · simp [Subtype.ext_iff]
    · next h =>
      simp only [reduceCtorEq, false_iff]
      rintro rfl
      exact h j.property
  | _ => simp [Insn.disable]

theorem enabled_disabled (i : Insn H K) :
    i.enabled .disabled ↔ ∃ j, i.disable = some j := by
  cases i with
  | core c =>
    constructor
    · intro h
      exact ⟨⟨c, h⟩, (disable_iff ..).mpr rfl⟩
    · rintro ⟨j, h⟩
      rw [(disable_iff ..).mp h]
      exact j.property
  | _ => simp [Insn.enabled, Features.disabled, Insn.disable]

theorem free_enabled (j : FeatureFree) (f : Features) : j.val.enabled f := by
  rcases j with ⟨i, ok⟩
  cases i with
  | wide _ v => cases v <;> first | rfl | contradiction
  | _ => first | rfl | contradiction

theorem decode_disabled (p : Profile) (f : Features) (rs : List Raw) (i : Concrete) :
    decode p .disabled rs = some i ↔ decode p f rs = some i ∧ ∃ j, i.disable = some j := by
  simp only [decode_iff, wellFormed, Bool.and_eq_true, enabled_disabled]
  constructor
  · rintro ⟨⟨ok, j, h⟩, enc⟩
    have on : i.enabled f := by
      rw [(disable_iff ..).mp h]
      exact free_enabled j f
    exact ⟨⟨⟨ok, on⟩, enc⟩, j, h⟩
  · rintro ⟨⟨⟨ok, _⟩, enc⟩, free⟩
    exact ⟨⟨ok, free⟩, enc⟩

end Silmaril.Proofs.Machine.BPF.ISA.Extended
