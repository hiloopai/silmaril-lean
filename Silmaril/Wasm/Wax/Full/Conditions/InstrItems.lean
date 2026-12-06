module

public import Silmaril.Wasm.Wax.Full.Conditions.Defs

@[expose] public section

/-! # Equations of the `instrItems` visitor

`instrItems` is total: it recurses on `sizeOf` and terminates by
`instrChildren_sizeOf_lt`. Its definition uses `List.attach` only to carry the membership
fact needed for termination. These equations restate it in its source form. -/

namespace Silmaril.Wasm.Wax.Full.Conditions

open Silmaril.Wasm.Wax.Full

theorem instrItems_ifAnnotation (c : Cond) (th : Located (List (Instr Loc)))
    (el : Option (Located (List (Instr Loc)))) (loc : Loc) (hints : Hints) :
    instrItems (.mk (.ifAnnotation c th el) loc hints) =
      [.cond loc c (th.desc.flatMap instrItems) (el.map (·.desc.flatMap instrItems))] :=
  instrItems.eq_1 c th el loc hints

theorem instrItems_mk (d : InstrDesc Loc) (info : Loc) (hints : Hints)
    (hd : ∀ c th el, d ≠ .ifAnnotation c th el) :
    instrItems (.mk d info hints) = (instrChildren d).flatMap instrItems := by
  rw [instrItems.eq_2 d info hints hd,
    List.flatMap_subtype (g := instrItems) (fun _ _ => rfl), List.unattach_attach]

end Silmaril.Wasm.Wax.Full.Conditions
