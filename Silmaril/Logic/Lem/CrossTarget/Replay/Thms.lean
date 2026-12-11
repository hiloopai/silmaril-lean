module

public import Silmaril.Logic.Lem.CrossTarget.Replay.Defs
public import Silmaril.Logic.Lem.Classes.Adapter.Thms
import Silmaril.Proofs.Logic.Lem.CrossTarget.Replay

/-! # Denotation with the full instance table at the original source scope -/

public section
namespace Silmaril.Logic.Lem.CrossTarget

open Core Elaboration

variable {ss : Sources} {t : Surface.Target} {d : Standard.Linked t ss} {k : Key}

/-- All factory notes survive in order, including unimported and later ones. -/
theorem finalFactories (d : Standard.Linked t ss) :
    (finalInventory d).context.factories = (classNotes d).filterMap (fun
      | .factory x q _ => some (x, q)
      | _ => none) :=
  Proofs.finalFactories (Spine.standard d)

/-- Every confirmed body denotes the registered symbol at its full scheme. -/
theorem Compared.value {w : World} {s} {b : Body w.frag s} (c : Compared w k b) :
    letI := w.types
    w.lookup k = some ⟨s, c.symbol⟩ ∧ w.runtime s c.symbol = b.value w.runtime :=
  Proofs.Compared_value c

/-- A successful retranslation denotes its own body, even when final replay differs. -/
theorem Spine.Replay.sourceValue {d : Spine t ss} (r : Spine.Replay d k) :
    letI := d.world.types
    InSources d.source.inputs r.scope.path r.decl.val ∧ active t r.decl.val ∧
      r.SourceValue (r.out.2.value d.world.runtime) := Proofs.sourceValue r

/-- For each type and dictionary assignment the original body, interpreted
at the final table, has exactly the value of the eagerly installed symbol. -/
theorem Spine.Replay.denotes {d : Spine t ss} (r : Spine.Replay d k) (ok : Compared d.world k r.out.2) :
    InSources d.source.inputs r.scope.path r.decl.val ∧ active t r.decl.val ∧
      d.world.lookup k = some ⟨r.out.1.lower, ok.symbol⟩ ∧
      r.SourceValue (d.world.runtime _ ok.symbol) := by
  obtain ⟨src, on, law⟩ := r.sourceValue
  exact ⟨src, on, ok.value.1, by rw [ok.value.2]; exact law⟩

namespace Replay
export Spine.Replay (denotes)
end Replay

namespace Factories
open Classes

variable {l r : World}
variable {ps : List (Key × Classes.Profile)} {xs : List (Classes.Entry l.frag)}
    {ys : List (Classes.Entry r.frag)} {n : Nat} {g : Goal n}

theorem aligned (hl : Classes.Adapter.Installed l ps xs) (hr : Classes.Adapter.Installed r ps ys) :
    Nonempty (Table l r ps) := Proofs.factoriesAligned hl hr

theorem Table.derivable_iff (table : Table l r ps)
    (hl : Classes.Adapter.Installed l ps xs) (hr : Classes.Adapter.Installed r ps ys) :
    Derivable xs g ↔ Derivable ys g := by
  rw [hl.unique table.hol, hr.unique table.isa, Derivable.map_iff, Derivable.map_iff]

/-- Each selection has an ordered resolution exactly when the other does.
This statement has no fuel limit. -/
theorem Table.exists_selected_iff (table : Table l r ps)
    (hl : Classes.Adapter.Installed l ps xs) (hr : Classes.Adapter.Installed r ps ys) :
    (∃ x, Selected xs (g := g) x) ↔ (∃ y, Selected ys (g := g) y) :=
  Proofs.factoriesSelect table hl hr

/-- Recover the same factory key, instantiation and prerequisite subtrees
at every node of two ordered resolutions. This compares choices, leaving
the values of the methods open. -/
theorem Table.selected_iff (table : Table l r ps)
    (hl : Classes.Adapter.Installed l ps xs) (hr : Classes.Adapter.Installed r ps ys)
    {x : Evidence l.frag g} {y : Evidence r.frag g} :
    Selected xs x ∧ Selected ys y ↔ ∃ t, Selected table.entries t ∧ t.map left = x ∧ t.map right = y :=
  Proofs.factoriesSelected table hl hr

end Factories

end Silmaril.Logic.Lem.CrossTarget
