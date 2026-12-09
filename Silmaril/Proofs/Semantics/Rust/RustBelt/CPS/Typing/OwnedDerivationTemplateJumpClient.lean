module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.TemplateJumpClient.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.TemplateJumpClient

open Silmaril.Semantics.Rust.RustBelt
open CPS Typing OwnedDerivation Lifetime
open CPS.Typing.OwnedDerivation.TemplateJumpClient

private def box : Slot := .whole (.initialized (.product fields))

private def unitSlice (name : String) : Expr × Slot :=
  (productOffsetPath (.var name) 0, .slice 1 (.initialized .unit))

private def intSlice (name : String) : Expr × Slot :=
  (productOffsetPath (.var name) 0, .slice 1 (.initialized .integer))

private def flagSlot (name : String) : Expr × Slot := (.var name, .value .boolean)

private theorem actual_arguments {scope : List String} {T : OwnedDerivation.Context} {data flag : String}
    (dataBound : data ∈ scope) (flagBound : flag ∈ scope) (dataOwned : intSlice data ∈ T) :
    ∀ i : Fin 3, JumpArgument scope T (jumpPaths data flag)[i.val] := by
  intro i
  have inside := i.isLt
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases cases with h | h | h
  · have position : i = (0 : Fin 3) := Fin.ext h
    subst i
    exact .var dataBound
  · have position : i = (1 : Fin 3) := Fin.ext h
    subst i
    exact .var flagBound
  · have position : i = (2 : Fin 3) := Fin.ext h
    subst i
    exact .offset (.var dataBound) dataOwned rfl

theorem derived : MainDerivation "return" body := by
  intro root
  let L : LocalCtx := [(root, [])]
  unfold body
  apply Body.new (n := 1) (by decide)
  apply Body.letContRecWithContract (entryL := L) #v["data", "flag", "offset"] (.template input)
    (by decide) (by decide) (by simp)
  · intro path member
    have only : .var "frame" = path := by
      simpa [LocalContract.captures, ContextTemplate.captures, input, TemplatePath.captured, frame] using member
    rw [← only]
    exact .var (by decide)
  · simp only [LocalContract.bind, input, ContextTemplate.plug, List.map_cons, List.map_nil,
      TemplatePath.instantiate, Vector.getElem_map, id_eq]
    change Body "return" L ["loop", "data", "flag", "offset", "frame", "return"]
      [unitSlice "data", frame, intSlice "data", flagSlot "flag"] loop
      [LocalTarget.withTemplate "loop" L input] L
    have takeFlag : Extract (.var "flag") (.value .boolean)
        [unitSlice "data", frame, intSlice "data", flagSlot "flag"]
        [unitSlice "data", frame, intSlice "data"] :=
      .perm (List.perm_middle (l₁ := [unitSlice "data", frame, intSlice "data"]) (l₂ := []))
    unfold loop
    apply Body.ifBool (.var (by decide)) (by simp [flagSlot])
    · unfold finish
      apply Body.releaseValue takeFlag
      apply Body.productContext (ProductContext.merge (p := .var "data") (owner := box)
        (fields := fields) (frame := [frame]) rfl (by simp [fields]) (.cons _ (.swap _ _ _)))
      apply Body.delete (ty := .initialized (.product fields)) (by decide) (.perm (.refl _))
      apply Body.delete (ty := .uninit 1) (by decide) (.perm (.refl _))
      apply Body.new (n := 0) (by decide)
      exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)
    · unfold retry
      apply Body.releaseValue takeFlag
      apply Body.boolLiteral true (by decide)
      refine Body.jumpTemplate (label := "loop") (input := input) (jumpPaths "data" "ready")
        ?_ (by decide) List.mem_cons_self (.refl _) ?_
      · exact actual_arguments (by decide) (by decide) (by simp)
      · change ContextIncl L [] [flagSlot "ready", unitSlice "data", frame, intSlice "data"]
          [unitSlice "data", frame, intSlice "data", flagSlot "ready"]
        exact .perm (List.perm_middle (l₁ := [unitSlice "data", frame, intSlice "data"]) (l₂ := [])).symm
  · apply Body.new (n := 1) (by decide)
    apply Body.intLiteral 23 (by decide)
    apply Body.assign (.layout .integer rfl) (.var (by decide)) (.var (by decide))
      (.whole (.uninit 1) (.initialized .integer) rfl)
      (.cons (.perm (.swap _ _ _)) (.cons (.perm (.refl _)) .nil))
    apply Body.productContext (ProductContext.packUnit (p := .var "source") (ty := .integer)
      (frame := [frame]) (.refl _))
    apply Body.productContext (ProductContext.split (p := .var "source") (owner := box)
      (fields := fields) (frame := [frame]) rfl (.refl _))
    apply Body.boolLiteral false (by decide)
    refine Body.jumpTemplate (label := "loop") (input := input) (jumpPaths "source" "start")
      ?_ (by decide) List.mem_cons_self (.refl _) ?_
    · exact actual_arguments (by decide) (by decide) (by simp [productParts, fields, intSlice, Layout.width, box, Slot.allocation, Contents.width, totalWidth])
    · change ContextIncl L [] [flagSlot "start", unitSlice "source", intSlice "source", frame]
        [unitSlice "source", frame, intSlice "source", flagSlot "start"]
      exact .perm ((List.perm_middle (l₁ := [unitSlice "source", intSlice "source", frame])
        (l₂ := [])).symm.trans (.cons _ (.swap _ _ _)))

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.TemplateJumpClient
