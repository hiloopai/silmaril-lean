module

public import Silmaril.Logic.Lem.Classes.Adapter.Names.Defs
import Silmaril.Logic.Lem.Resolution.Modules.Thms

public section
namespace Silmaril.Logic.Lem.Classes.Adapter.Proofs.Names
open Elaboration (Namespace Key)

theorem classKey_iff (ns : Namespace) (xs k : Key) :
    classKey ns xs = some k ↔ ClassName ns xs k := by
  induction xs generalizing ns with
  | nil => simp [classKey, ClassName]
  | cons x xs ih =>
    cases xs with
    | nil =>
      constructor
      · intro h; exact ⟨x, ns, rfl, .here _, h⟩
      · rintro ⟨y, m, hy, h, slot⟩
        cases Option.some.inj hy
        cases h
        exact slot
    | cons y ys =>
      rw [classKey, Option.bind_eq_some_iff]
      constructor
      · rintro ⟨m, h, j⟩
        obtain ⟨z, u, last, hm, slot⟩ := (ih m).mp j
        exact ⟨z, u, last, .child h hm, slot⟩
      · rintro ⟨z, u, last, hm, slot⟩
        cases hm with
        | child h tail => exact ⟨_, h, (ih _).mpr ⟨z, u, last, tail, slot⟩⟩

theorem lookupClass_iff (ns : Namespace) (cs : List Class) (path : Surface.Path) (c : Class) :
    lookupClass ns cs path = some c ↔ ClassName ns (Elaboration.components path) c.path ∧
      ∃ left right, cs = left ++ c :: right ∧ ∀ r ∈ left, r.path ≠ c.path := by
  simp [lookupClass, Option.bind_eq_some_iff, classKey_iff, List.find?_eq_some_iff_append]

theorem overlay_slots (ns m : Namespace) (x : String) :
    typeSlots (ns.overlay m) [x] =
      bif (classKey m [x]).isSome || (m.typeAt [x]).isSome || (m.typeBindingAt [x]).isSome then
        typeSlots m [x] else typeSlots ns [x] :=
  ns.overlay_typeSlots m x

theorem qualified_slots (ns m : Namespace) (x y : String) (ys : Key)
    (h : m.modules.lookup x = none) :
    typeSlots (ns.overlay m) (x :: y :: ys) = typeSlots ns (x :: y :: ys) := by
  have eq : (ns.overlay m).modules.lookup x = ns.modules.lookup x := by
    change (m.modules ++ ns.modules).lookup x = _
    simp [List.lookup_append, h]
  simp only [typeSlots, classKey, Namespace.typeAt, Namespace.typeBindingAt, eq]

theorem installed_slots (s : Elaboration.Scope) (x : String) (ms : List Surface.Method)
    (ks : List (String × Elaboration.Shape.Binding)) (d : Surface.DeclNode) :
    let t := s.install (classNames s x ms ks) d
    typeSlots t.visible [x] = (some (s.key x), none, none) ∧
      typeSlots t.exports [x] = (some (s.key x), none, none) := by
  simp only [Elaboration.Scope.install, Elaboration.Scope.advance, classNames, Elaboration.Scope.publish]
  rw [overlay_slots, overlay_slots]
  simp [typeSlots, classKey, Namespace.symbols, Namespace.typeAt, Namespace.typeBindingAt]

end Silmaril.Logic.Lem.Classes.Adapter.Proofs.Names
