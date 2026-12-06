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

/-- A compositional sufficient condition for an empty result: an ordinary node (not
`ifAnnotation`) whose children all have no items has none. -/
theorem instrItems_mk_eq_nil (d : InstrDesc Loc) (info : Loc) (hints : Hints)
    (hd : ∀ c th el, d ≠ .ifAnnotation c th el)
    (h : ∀ c ∈ instrChildren d, instrItems c = []) :
    instrItems (.mk d info hints) = [] := by
  rw [instrItems_mk d info hints hd, List.flatMap_eq_nil_iff]
  exact h

end Silmaril.Wasm.Wax.Full.Conditions
