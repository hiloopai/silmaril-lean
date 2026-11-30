module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.ProductClient.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ProductClient

open Silmaril.Semantics.Rust.RustBelt.CPS
open Typing OwnedDerivation OwnedDerivation.ProductClient

private abbrev scope : List String := ["outer", "source", "frame", "return"]
private abbrev p : Expr := .var "outer"
private abbrev frame : Expr × Slot := (.var "frame", .whole (.uninit 1))
private abbrev productSlot : Slot := .slice 2 (.initialized (.product fields))
private abbrev tagPart : Expr × Slot := (productOffsetPath p 0, .slice 2 (.uninit 1))
private abbrev padding : Expr × Slot := (productOffsetPath p 2, .slice 2 (.uninit 0))
private abbrev unitField : Expr × Slot :=
  (productOffsetPath (sumPayloadPath p) 0, .slice 2 (.initialized .unit))
private abbrev taggedField : Expr × Slot :=
  (productOffsetPath (sumPayloadPath p) 0, .slice 2 (.initialized tagged))

private theorem cleanup_derived {L : LocalCtx} :
    Body "return" L scope [taggedField, unitField, tagPart, padding, frame] (cleanup p) := by
  apply Body.productContext (ProductContext.merge (p := sumPayloadPath p)
    (owner := productSlot) (fields := fields) (frame := [tagPart, padding, frame]) rfl
    (by simp [fields]) (.swap _ _ _))
  unfold cleanup
  apply Body.deleteParts (p := p) (variants := variants) (payload := .product fields)
    (rest := [frame]) (.var (by decide)) List.mem_cons_self (.swap _ _ _)
  apply Body.delete (ty := .uninit 1) (rest := []) (by decide) (.perm (.refl _))
  apply Body.new (n := 0) (by decide)
  exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)

private theorem projection_derived {L : LocalCtx} :
    Body "return" L scope (caseParts p 2 variants (.product fields) ++ [frame])
      (.case (.read .na1 (productOffsetPath (sumPayloadPath p) 0)) [cleanup p]) := by
  have take : Extract taggedField.1 taggedField.2
      (caseParts p 2 variants (.product fields) ++ [frame]) [unitField, tagPart, padding, frame] :=
    .splitProduct (p := sumPayloadPath p) (owner := productSlot) (fields := fields)
      (frame := [tagPart, padding, frame]) (rest := [unitField]) rfl (.swap _ _ _) (.swap _ _ _)
  apply Body.caseOwn (variants := [.unit]) [(cleanup p, .whole)]
    (.offset (.offset (.var (by decide)))) rfl take rfl
  intro i payload e mode lookup arm
  cases i with
  | zero =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj arm)
    exact cleanup_derived
  | succ i => simp at lookup

private theorem inspect_derived {L : LocalCtx} :
    Body "return" L scope [(p, .whole (.initialized (.sum variants))), frame] (inspect p) := by
  unfold inspect
  apply Body.caseOwn (variants := variants) [(_, .split)]
    (.var (by decide)) rfl (.perm (.refl _)) rfl
  intro i payload e mode lookup arm
  cases i with
  | zero =>
    have same : payload = .product fields := (Option.some.inj lookup).symm
    subst payload
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj arm)
    exact projection_derived
  | succ i => simp [variants] at lookup

theorem product_case_derived {L : LocalCtx} : Body "return" L ["return"] [] productCaseBody := by
  unfold productCaseBody
  apply Body.new (n := 1) (by decide)
  apply Body.new (n := 1) (by decide)
  apply Body.sumUnit (variants := [.unit]) (tag := 0) (rest := [frame]) (by decide) rfl (.refl _)
  apply Body.productContext (ProductContext.packUnit (p := .var "source") (ty := tagged)
    (frame := [frame]) (.refl _))
  apply Body.new (n := 2) (by decide)
  apply Body.sumMove (variants := variants) (tag := 0) (payload := .product fields) (rest := [frame])
    (by decide) (by decide) rfl (.refl _)
  apply Body.delete (ty := .uninit 1) (rest := [(p, .whole (.initialized (.sum variants))), frame])
    (by decide) (.perm (.swap _ _ _))
  exact inspect_derived

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ProductClient
