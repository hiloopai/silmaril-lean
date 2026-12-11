module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Thms

/-! # Reading the first matching arm of a checked set pattern -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Cases
open Core Elaboration Literals Equations Enumeration

/-- The list must enumerate the set without repetitions. -/
def dispatch {α β : Type} (xs : List α) (empty : β) (one : α → β) (many : β) : β :=
  match xs with
  | [] => empty
  | [x] => one x
  | _ :: _ :: _ => many

variable {w : World} (h : Carriers w.types)

abbrev Kit := Σ lib : Supply w.types, @Patterns.Kit w.types _ h lib w.runtime

def atWorld {D : TypeModel} {g : Carriers D} {lib : Supply D}
    (v : Patterns.Support w.frame g lib) : Kit h := by
  obtain ⟨laws, ⟨hd, i⟩, _⟩ := v
  cases hd
  exact ⟨lib, laws, i⟩

variable {t r fs} {p : Standard.Prepared t} (b : DevelopmentWith r p.types fs)
  (part : Component p.rules r p.types) (g : Carriers b.world.types)

def kit? : Option (Kit g) :=
  let lib := (Component.right (a := Standard.siteRules t) (b := p.libraryRules) rfl).trans p.cataloguePart
  let coll := (Component.right (a := p.printerRules.union p.wordRules p.selected.symm)
    (b := rules p.collections t) rfl).trans (lib.trans part)
  (p.setPatterns coll b.world b.files.extension.rules_eq b.files.extension.types_eq).map (atWorld g)

/-- Pattern tests come from the case resolver. The display syntax has a
separate inclusion of the same primitive model. -/
def tests : ListBasis b.world :=
  let casesPart := p.casePart (p.syntaxPart (p.expressionPart.trans part))
  let patterns := (Component.right (a := p.viewRules) (b := Pattern.Linker.rulesWith p.patterns t p.types) rfl).trans casesPart
  (Pattern.Linker.imports patterns b.files.extension.rules_eq b.files.extension.types_eq).tests

abbrev Reading {a : Ty 0} (x : Closed w a) := {v : @Val 0 w.types Fin.elim0 a // value x = v}
abbrev Reader (w : World) (a : Ty 0) := (x : Closed w a) → Option (Reading x)

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Cases
