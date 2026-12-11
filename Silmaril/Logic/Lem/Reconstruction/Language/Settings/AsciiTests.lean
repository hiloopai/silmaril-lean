module

import Silmaril.Logic.Lem.Reconstruction.Language.Settings.Ascii
import Silmaril.Logic.Lem.Reconstruction.Language.Empty

/-! # Printer metadata preserves lexical namespaces -/

namespace Silmaril.Logic.Lem.Reconstruction.Language.Settings.Ascii.Tests
open Core Elaboration

private def path (x : String) : Surface.Path := ⟨⟨default, x⟩, []⟩
private def head : TypeCtor := ⟨["Origin"], "T", 1, 0⟩
private def ns : Namespace := .table ["Demo"] [("M", ["Demo","M"]), ("x", ["Demo","x"])]
  [("M", .table ["Origin"] [] [] {types := [("T", head)]})] {typeReservations := [("C", ["Demo","C"])]}
private def s : Scope := {path := ["Demo"], visible := ns, adapted := true}
private def ty : Surface.Path := ⟨(path "M").root, [(path "T").root]⟩

private def mark : Label .hol s .all .ty ty "Carrier" :=
  ⟨rfl, by decide, by decide, .nominal head, rfl⟩

example : (read? .hol s .all .mod (path "M") "Module").map (·.referent) = some (.mod ["Origin"]) := rfl
example : (read? .hol s .all .ty (path "C") "Class").map (·.referent) = some (.cls ["Demo", "C"]) := rfl
example : read? .isabelle s (.only [.hol]) .ty ty "Carrier" = none := rfl
example : read? .hol s .all .ty ty "not ascii" = none := rfl
example : read? .hol s .all .mod (path "M") "λ" = none := rfl

private def binding : Datatype.Source.Entry := ⟨⟨[], [], []⟩, .bool, none⟩

example : subject (.table ["Demo"] [] [] {typeBindings := [("nat", binding)]}) .ty (path "nat") =
    some (.binding binding) := rfl

/-- The existence of a value alone cannot supply either subject. -/
example (h : Label .hol s .all .ty (path "x") "X") : False := by
  have bad : none = some h.referent := h.found
  cases bad

example (h : Label .hol s .all .mod (path "x") "X") : False := by
  have bad : none = some h.referent := h.found
  cases bad

private def src := decl default .all .ty ty "Carrier"
private def after := s.install (publication "Carrier") src.val

example (g : Store) : DeclTyped .hol s g src after g := typed mark rfl rfl

example : after.exports.symbols.sources = [(s.key "ascii_rep Carrier", src.val)] := rfl
example : after.visible.typeAt ["Carrier"] = none ∧ after.visible.typeAt ["M","T"] = some head := ⟨rfl, rfl⟩

private def policy := (Directives.Linker.rules .hol).union (rules .hol) rfl
private def w := World.start policy .unit
private theorem includeLabels : (rules .hol).Included policy :=
  (Component.right (D := .unit) (a := Directives.Linker.rules .hol) (b := rules .hol) rfl).rules

example (I : Language.Basis .unit) :
    Transition I rfl (Symbols.empty w) (Symbols.empty w) (.install (installed (sp := default) mark)) (.done w)
      (.install (checked mark includeLabels rfl) (provided (w := w) rfl) (.done w)) :=
  transition mark includeLabels rfl I rfl (Symbols.empty w) (.done w) rfl

end Silmaril.Logic.Lem.Reconstruction.Language.Settings.Ascii.Tests
