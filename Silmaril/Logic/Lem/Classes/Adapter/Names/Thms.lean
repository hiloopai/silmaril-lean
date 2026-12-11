module

public import Silmaril.Logic.Lem.Classes.Adapter.Names.Defs
import Silmaril.Proofs.Logic.Lem.Classes.Adapter.Names

/-! # Precedence of class names, nominals and abbreviations -/

public section
namespace Silmaril.Logic.Lem.Classes.Adapter
open Elaboration (Namespace Key)

/-- A module path can use aliases. Its final reservation supplies the canonical key. -/
theorem classKey_iff (ns : Namespace) (xs k : Key) :
    classKey ns xs = some k ↔ ClassName ns xs k :=
  Proofs.Names.classKey_iff ns xs k

/-- Recover the first frozen class at the reserved path. A same-named
class elsewhere cannot satisfy the lookup. -/
theorem lookupClass_iff (ns : Namespace) (cs : List Class) (path : Surface.Path) (c : Class) :
    lookupClass ns cs path = some c ↔ ClassName ns (Elaboration.components path) c.path ∧
      ∃ left right, cs = left ++ c :: right ∧ ∀ r ∈ left, r.path ≠ c.path :=
  Proofs.Names.lookupClass_iff ns cs path c

/-- Opening or publishing a name selects all of its type information
from one scope. An absent incoming name leaves every channel intact. -/
theorem overlay_slots (ns m : Namespace) (x : String) :
    typeSlots (ns.overlay m) [x] =
      bif (classKey m [x]).isSome || (m.typeAt [x]).isSome || (m.typeBindingAt [x]).isSome then
        typeSlots m [x] else typeSlots ns [x] :=
  Proofs.Names.overlay_slots ns m x

/-- A local type or class declaration leaves qualified paths intact
unless the module prefix is itself rebound. -/
theorem qualified_slots (ns m : Namespace) (x y : String) (ys : Key)
    (h : m.modules.lookup x = none) :
    typeSlots (ns.overlay m) (x :: y :: ys) = typeSlots ns (x :: y :: ys) :=
  Proofs.Names.qualified_slots ns m x y ys h

/-- A class publication hides any earlier type at this spelling and
exports the original key without an abbreviation or nominal head. -/
theorem installed_slots (s : Elaboration.Scope) (x : String) (ms : List Surface.Method)
    (ks : List (String × Elaboration.Shape.Binding)) (d : Surface.DeclNode) :
    let t := s.install (classNames s x ms ks) d
    typeSlots t.visible [x] = (some (s.key x), none, none) ∧
      typeSlots t.exports [x] = (some (s.key x), none, none) :=
  Proofs.Names.installed_slots s x ms ks d

end Silmaril.Logic.Lem.Classes.Adapter
