module

public import Silmaril.Wasm.Binaryen.Toolkit.WatParse

@[expose] public section

/-! # Numeric value parser inverses

These lemmas invert the existing canonical numeric value renderer and lift that inverse over
parameter/result lists. They are the production premises needed by the canonical type inverse.
-/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat

inductive NumVal : ValType → Prop
  | i32 : NumVal (.num (.int .i32))
  | i64 : NumVal (.num (.int .i64))
  | f32 : NumVal (.num (.float .f32))
  | f64 : NumVal (.num (.float .f64))

theorem value_inverse {t : ValType} (h : NumVal t) :
    ∃ x, valueSyntax? t = some x ∧ parseValue? x = some t := by
  cases h <;> simp [valueSyntax?, parseValue?]

theorem values_inverse {ts : List ValType} (h : ∀ t ∈ ts, NumVal t) :
    ∃ xs, ts.mapM valueSyntax? = some xs ∧ xs.mapM parseValue? = some ts := by
  induction ts with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons t ts ih =>
    obtain ⟨x, hx, hxp⟩ := value_inverse (h t (by simp))
    obtain ⟨xs, hxs, hxsp⟩ := ih (fun t ht => h t (by simp [ht]))
    refine ⟨x :: xs, ?_, ?_⟩ <;>
      simp [List.mapM_cons, hx, hxs, hxp, hxsp]

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
