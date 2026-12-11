module

public import Silmaril.Logic.Lem.Elaboration.Defs

/-! # Keeping the extension of a checked import batch -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Refactoring.Imports
open Elaboration
variable {r : Rules} {D : Core.TypeModel} {fs : List Surface.File}

attribute [local irreducible] buildWith validateAgainst

/-- Keep the boundary between imports and new definitions available to
equation checks. Appending the suffix gives the ordinary linker result. -/
def suffix (hooks : Hooks (some r) D) (b : DevelopmentWith r D fs) (gs : List Surface.File) :
    Check {c : Build r.target b.exports b.world gs // linkAfter hooks b gs = .ok (b.append c)} :=
  if valid : r.validTypes then
    if on : r.target matches .hol | .isabelle | .ocaml | .coq | .lem then
      match names : validateAgainst b.exports gs with
      | .error err => .error err
      | .ok _ =>
        match built : buildWith r.target b.exports b.world
          (Hooks.forward (w := World.start r D) hooks b.files.extension) gs.length gs with
        | .error err => .error err
        | .ok c => .ok ⟨c, by
          simp [linkAfter, valid, names, built]
          exact ite_eq_left on⟩
    else reject default "unsupported target for refactoring"
  else reject default "invalid built-in type namespace"

end Silmaril.Logic.Lem.Directives.Refactoring.Imports
