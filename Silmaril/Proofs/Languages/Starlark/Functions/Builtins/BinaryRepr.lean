module

public import Silmaril.Languages.Starlark.Functions.Builtins.BinaryRepr.Operational.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.StringQuote.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins.BinaryRepr

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Functions.Builtins.BinaryRepr

theorem renders_iff (payload : Array UInt8) (out : Except Error Value) :
    Renders payload out ↔ render payload = out := by
  have sound : ∀ {out}, Renders payload out → render payload = out := by
    intro out ran
    cases ran with
    | rendered quoted fits =>
      rw [← (quotedStringBytes_iff ..).mp quoted] at fits ⊢
      simp only [List.length_cons] at fits
      simp [render, checkSequenceSize, quoteStringSize_eq_length, Nat.one_add, fits, bind, Except.bind, pure, Except.pure]
    | oversized quoted tooLarge =>
      rw [← (quotedStringBytes_iff ..).mp quoted] at tooLarge ⊢
      simp only [List.length_cons] at tooLarge
      simp [render, checkSequenceSize, quoteStringSize_eq_length, Nat.one_add, Nat.not_le.mpr tooLarge, bind, Except.bind]
  refine ⟨sound, ?_⟩
  intro computed
  have quoted := (quotedStringBytes_iff ⟨payload⟩ _).mpr rfl
  by_cases fits : (98 :: quoteStringBytes ⟨payload⟩).length ≤ sequenceSizeLimit
  · have ran := Renders.rendered quoted fits
    exact ((sound ran).symm.trans computed) ▸ ran
  · have ran := Renders.oversized quoted (Nat.lt_of_not_ge fits)
    exact ((sound ran).symm.trans computed) ▸ ran

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins.BinaryRepr
