module

public import Silmaril.Logic.Lem.Classes.Adapter.History.Defs
public import Silmaril.Logic.Lem.Classes.Adapter.Thms
public import Silmaril.Logic.Lem.Classes.Resolution.Bound.Thms
import Silmaril.Proofs.Logic.Lem.Classes.Adapter.History

/-! # Priority in the preceding class history -/

public section
namespace Silmaril.Logic.Lem.Classes.Adapter

open Core
open Elaboration (Namespace World Key)
variable {w : World} {ps : List (Key × Profile)} {rs : List (Entry w.frag)}

/-- Every factory is retained exactly once per registration, even outside
the client's lexical imports. -/
theorem inventory_factories (ns : List Note) (scope : Namespace) :
    (inventory ns scope).context.factories = ns.filterMap Note.registration? :=
  Proofs.History.inventory_factories ns scope

/-- Well-typed lookup at every canonical key suffices to load the exact table. -/
theorem Installed.load (h : Installed w ps rs) : load w ps = some ⟨rs, h⟩ :=
  Proofs.History.load_complete h

/-- The class-specific list keeps the registrations in order and certifies
the symbol at every position. -/
theorem Installed.registrations {ns : List Note} {u : Namespace}
    (h : Installed w (inventory ns u).context.factories rs) (c : Class) :
    Installed w (registrations ns c) (Search.candidates rs c) := by
  rw [inventory_factories] at h
  exact Proofs.History.filter_class h c

/-- At a fixed world, equal registrations in each class suffice for equal
search at every depth, including the chosen factory of every prerequisite. -/
theorem resolve_history {ms ns : List Note} {u v : Namespace} {ss : List (Entry w.frag)}
    (hr : Installed w (inventory ms u).context.factories rs)
    (hs : Installed w (inventory ns v).context.factories ss)
    (same : ∀ c, registrations ms c = registrations ns c) {n} (g : Goal n) (depth : Nat) :
    resolve rs depth g = resolve ss depth g :=
  resolve_of_class_order (fun c => (hr.registrations c).unique ((same c).symm ▸ hs.registrations c)) g depth

end Silmaril.Logic.Lem.Classes.Adapter

namespace Silmaril.Logic.Lem.Classes
open Core
variable {F : Fragment} {rs : List (Entry F)} {n N depth : Nat}
  {g : Goal n} {r : Entry F} {rank : Class → Fin N}

/-- At a rigid goal exactly the first candidate with finitely derivable
prerequisites wins. A parameter has no root factory. -/
theorem RankedDefaults.root_iff (h : RankedDefaults rs rank) (hd : Search.bound rank g ≤ depth) :
    (∃ e, resolve rs depth g = .found e ∧ e.root = some r) ↔
      isParam g.arg = false ∧ Viable rs g r ∧
      ∃ left right, rs = left ++ r :: right ∧ ∀ q ∈ left, ¬ Viable rs g q :=
  Proofs.History.root_iff h hd

/-- Swapping two distinct viable entries at the front changes the
selected evidence. This also covers an ordinary instance and a default. -/
theorem RankedDefaults.swap_changes (a b : Entry F) (diff : a ≠ b)
    (h : RankedDefaults (a :: b :: rs) rank) (hd : Search.bound rank g ≤ depth)
    (rigid : isParam g.arg = false) (ha : Viable (a :: b :: rs) g a)
    (hb : Viable (a :: b :: rs) g b) :
    resolve (a :: b :: rs) depth g ≠ resolve (b :: a :: rs) depth g :=
  Proofs.History.swap_changes a b diff h hd rigid ha hb

end Silmaril.Logic.Lem.Classes
