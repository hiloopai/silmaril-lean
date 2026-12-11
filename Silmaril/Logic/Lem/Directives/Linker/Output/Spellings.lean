module

public import Silmaril.Logic.Lem.Elaboration.File.Defs

/-! # Target-independent ASCII spellings written in signatures -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Output
open Elaboration

/-- A spelling declared on a class method applies even at targets where
the method is unavailable. It does not provide an implementation. -/
inductive Spells : Surface.DeclNode → String → String → Prop where
  | spec {x y ty} : Spells (.spec x (some y) ty) x.val y
  | method {a b c ms m y} : m ∈ ms → m.ascii = some y → Spells (.classDef a b c ms) m.name.val y

def names (parent : Key) : Surface.DeclNode → List (Key × String)
  | .spec x (some y) _ => [(parent ++ [x.val], y)]
  | .classDef _ _ _ ms => ms.filterMap fun m => m.ascii.map (parent ++ [m.name.val], ·)
  | _ => []

/-- Ordinary val specifications need not create jobs. Inspect the
original files for signature defaults, including nested modules. -/
def block (parent : Key) : List Surface.Decl → List (Key × String)
  | [] => []
  | ⟨_, .moduleDef x ds⟩ :: rest => block (parent ++ [x.val]) ds ++ block parent rest
  | d :: rest => names parent d.val ++ block parent rest
termination_by ds => sizeOf ds

def spellings (fs : List Surface.File) : List (Key × String) :=
  fs.flatMap fun f => (Elaboration.moduleName f).toList.flatMap fun m => block [m] f.decls

end Silmaril.Logic.Lem.Directives.Linker.Output
