module

public import Silmaril.Logic.Lem.Directives.Linker.Output.Check
public import Silmaril.Logic.Lem.Directives.Process
public import Silmaril.Logic.Lem.Elaboration.Thms
import Silmaril.Proofs.Logic.Lem.Directives.Linker.Output.Origin
import Silmaril.Proofs.Logic.Lem.Directives.Linker.Output.Names
import Silmaril.Proofs.Logic.Lem.Directives.Linker.Output.Spellings

/-! # Source coverage, qualified names and compile messages -/

public section
namespace Silmaril.Logic.Lem.Directives.Linker.Output
open Elaboration

/-- One history row agrees with the source-order directive processor.
Modules can be renamed only once per target. -/
theorem update (h : History) (sym : Subject) (op : Admin) (l : Surface.Span)
    (free : sym.kind == .mod → (read h sym).renamed = none) :
    (read h sym).update l sym.kind op = .ok (read ((sym, op) :: h) sym) :=
  Proofs.update h sym op l free

theorem other (h : History) (sym x : Subject) (op : Admin) (different : x ≠ sym) :
    read ((x, op) :: h) sym = read h sym :=
  Proofs.other h sym x op different

/-- Renamed segments never change the identity used to resolve descendants. -/
theorem modules_append (h : History) (t : Surface.Target) (parent xs ys : Key) :
    modules h t parent (xs ++ ys) = modules h t parent xs ++ modules h t (parent ++ xs) ys :=
  Proofs.modules_append h t parent xs ys

theorem identifier_value (h : History) (t : Surface.Target) (parent : Key) (x : String) (ascii : Bool) :
    let sym := (⟨.function, parent ++ [x]⟩ : Subject)
    let alt := if ascii then (read h sym).ascii else none
    identifier h t sym ascii =
      some ⟨modules h t [] parent ++ [alt.getD ((read h sym).renamed.getD x)], alt.isSome⟩ :=
  Proofs.identifier_value h t parent x ascii

variable {t : Surface.Target} {h : History} {k : Key} {text : String}

/-- Signature spellings are exactly the written names at their original
paths, regardless of the hook that handled the specification. -/
theorem spelling_iff {fs : List Surface.File} {y : String} :
    (k, y) ∈ spellings fs ↔ ∃ parent d x, InSources fs parent d ∧ Spells d x y ∧ k = parent ++ [x] :=
  Proofs.spelling_iff

theorem signature_recorded {fs js parent d x y} (rs : Records t fs js h) (src : InSources fs parent d)
    (sp : Spells d x y) : (⟨.function, parent ++ [x]⟩, .ascii y true) ∈ h :=
  Proofs.signature_recorded rs src sp

/-- No selected presentation directive from any linked file can disappear
in a successful readback, even when it refers to an imported identity. -/
theorem recorded {reg w fs d kind op owner} (b : Build t reg w fs) (rs : Records t fs b.files.jobs.reverse h)
    (src : InSources fs owner (.directive d)) (on : installs t d) (admin : operation d = some (kind, op)) :
    ∃ s k, s.path = owner ∧ Metadata s d ⟨kind, k⟩ op ∧ (⟨kind, k⟩, op) ∈ h :=
  Proofs.recorded b rs src on admin

theorem warning_iff {used : List Key} :
    (k, text) ∈ warnings h used ↔ k ∈ used ∧ LastMessage h k text :=
  Proofs.warning_iff

/-- Each emitted message has an active source occurrence whose address
resolves to exactly the reported key. -/
theorem warning_origin {reg w fs used} (b : Build t reg w fs) (rs : Records t fs b.files.jobs.reverse h)
    (hit : (k, text) ∈ warnings h used) :
    ∃ s : Scope, ∃ ts path, InSources fs s.path (.directive (.compileMessage ts path text)) ∧
      selected t ts ∧ Address s.visible .function path k :=
  Proofs.warning_origin b rs hit

end Silmaril.Logic.Lem.Directives.Linker.Output
