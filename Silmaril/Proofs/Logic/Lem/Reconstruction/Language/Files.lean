module

public import Silmaril.Logic.Lem.Reconstruction.Language.Files

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Proofs
open Elaboration
variable {t : Surface.Target} {a : Selection} {g u : Store} {j : Job} {js : List Job}
    {reg out : Registry} {f : Surface.File} {b : Outline} {fs : List Surface.File}

theorem item : JobTyped t g j u ↔ Nonempty (Item t g j u) := by
  constructor
  · intro h
    cases h with
    | definition ok x => exact ⟨.definition ok (Demand.judges_iff.mp x).some⟩
    | claim h i x => exact ⟨.claim h i (Demand.judges_iff.mp x).some⟩
    | sized q ts => exact ⟨.sized q (q.judges_iff.mp ts).some⟩
    | install h => exact ⟨.install (installs_iff.mp h).some⟩
  · rintro ⟨x⟩
    cases x with
    | definition ok x => exact .definition ok (Demand.judges_iff.mpr ⟨x⟩)
    | claim h i x => exact .claim h i (Demand.judges_iff.mpr ⟨x⟩)
    | sized q ts => exact .sized q (q.judges_iff.mpr ⟨ts⟩)
    | install h => exact .install (installs_iff.mpr ⟨h⟩)

theorem trace : Checks t g js u ↔ Nonempty (Language.Trace t g js u) := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨.nil _⟩
    | cons h _ ih => exact ⟨.cons (item.mp h).some ih.some⟩
  · rintro ⟨x⟩
    induction x with
    | nil => exact .nil _
    | cons x _ ih => exact .cons (item.mpr ⟨x⟩) ih

theorem file : FileTyped a reg g f b u ↔ Nonempty (FileTree a reg g f b u) := by
  unfold FileTyped
  rw [Whole.block_iff (s := a.scope reg f b.name) (ds := f.decls) rfl, trace]
  exact ⟨fun ⟨h, ⟨x⟩, ⟨y⟩⟩ => ⟨⟨h, x, y⟩⟩, fun ⟨c⟩ => ⟨c.boundary, ⟨c.block⟩, ⟨c.trace⟩⟩⟩

theorem chain : ChainTyped a reg g fs out u ↔ Nonempty (ChainTree a reg g fs out u) := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨.nil _ _⟩
    | cons h _ ih => exact ⟨.cons (file.mp h).some ih.some⟩
  · rintro ⟨x⟩
    induction x with
    | nil => exact .nil _ _
    | cons x _ ih => exact .cons (file.mpr ⟨x⟩) ih

end Silmaril.Logic.Lem.Reconstruction.Language.Proofs
