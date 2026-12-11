module

public import Silmaril.Logic.Lem.Sugar.Adapter.Check
public import Silmaril.Logic.Lem.Elaboration.Defs
public import Silmaril.Logic.Lem.Indreln.Compile.Symbols
public import Silmaril.Logic.Lem.Pattern.Primitives.Symbols
public import Silmaril.Logic.Lem.Sugar.Sets.Symbols

/-! # Higher expressions as a component of the standard file linker -/

@[expose] public section
namespace Silmaril.Logic.Lem.Sugar.Adapter
open Core Pattern
open Elaboration (Basis World Rules includeThrough)

variable {D : TypeModel}

/-- Data and list operators already belong to the initial world. -/
abbrev seed := Primitives.fragment.sum Sets.fragment

def seedEq : seed.SymbolEq := Primitives.symbolEq.sum Sets.symbolEq

def seedModel (h : Sets.Realizes D) : Model seed :=
  Primitives.model.sum (Sets.model h)

def standardRules (target : Surface.Target) (h : Sets.Realizes D) (p : Profile := {}) : Rules :=
  { rules target p with basis := Basis.onWith (seedModel h) seedEq }

/-- Use the actual runtime inclusions after every declaration and import. -/
def worldKit {views : ViewLaws} {r : Rules} (w : World) (hr : w.rules = some r) (hd : w.types = D)
    (h : Sets.Realizes D) (i : @Includes D _ _ (w.runtimeAt hd) (seedModel h))
    (q : Option (@Full D _ (w.runtimeAt hd)) := none) : Kit w.frame views :=
  match D, hd, h, i, q with
  | _, rfl, h, i, q =>
    letI := w.types
    { data := w.dataIncludes hr rfl
      lists := w.listsIncludes hr rfl
      primitives := includeThrough i ⟨Hom.left, rfl⟩
      sets := ⟨h, includeThrough i ⟨Hom.right, rfl⟩⟩
      full? := q }

/-- Iterate lists and inline sets at any type. Build sets over Boolean,
natural, product and list values. Full domains must be Boolean products. -/
def standard (target : Surface.Target) (h : Sets.Realizes D) (p : Profile := {}) :
    Elaboration.Adapter (standardRules target h p) D := fun _ part =>
  hooks (target := target) (p := p) part.rules fun w hr hd =>
    some (worldKit w hr hd h (includeThrough (part.includes hr hd) (Basis.onSelf (seedModel h))))

/-- The logical component also admits quantification over arbitrary carriers. -/
noncomputable def logicalRules (target : Surface.Target) (h : Sets.Realizes D) (p : Profile := {}) :
    Rules :=
  { rules target p with
    basis := Basis.onWith ((seedModel h).sum Indreln.Compile.quantifierModel)
      (seedEq.sum Indreln.Compile.quantifierEq) }

noncomputable def logical (target : Surface.Target) (h : Sets.Realizes D) (p : Profile := {}) :
    Elaboration.Adapter (logicalRules target h p) D := fun _ part =>
  hooks (target := target) (p := p) part.rules fun w hr hd =>
    let i := includeThrough (part.includes hr hd)
      (Basis.onSelf ((seedModel h).sum Indreln.Compile.quantifierModel))
    some (worldKit w hr hd h (includeThrough i ⟨Hom.left, rfl⟩)
      (some (includeThrough i ⟨Hom.right, rfl⟩)))

end Silmaril.Logic.Lem.Sugar.Adapter
