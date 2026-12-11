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

theorem declaration {s z d} : DeclTyped t s g d z u ↔ ∃ x : Declaration t s g z u, x.source = d := by
  constructor
  · intro h; cases h with
    | atomic a r ok => exact ⟨.atomic d a r (trace.mp ok).some, rfl⟩
    | @nest span name body inner js _ fresh layout ok =>
      obtain ⟨child⟩ := (Whole.block_iff (ds := body) rfl).mp layout
      refine ⟨.nest span name fresh child (trace.mp ok).some, ?_⟩
      simp only [Declaration.source, Whole.Block.erase_eq]
  · rintro ⟨x, rfl⟩; cases x with
    | atomic d act r ts => exact .atomic act r (trace.mpr ⟨ts⟩)
    | nest span name fresh child ts =>
      simp only [Declaration.source, Whole.Block.erase_eq]
      exact .nest fresh ((Whole.block_iff rfl).mpr ⟨child⟩) (trace.mpr ⟨ts⟩)

private theorem split {xs ys} (h : Language.Trace t g (xs ++ ys) u) :
    ∃ v, ∃ a : Language.Trace t g xs v, ∃ b : Language.Trace t v ys u, a.append b = h := by
  induction xs generalizing g with
  | nil => exact ⟨g, .nil g, h, rfl⟩
  | cons _ _ ih =>
    cases h with
    | cons x xs =>
      obtain ⟨v, a, b, rfl⟩ := ih xs
      exact ⟨v, .cons x a, b, rfl⟩

theorem uncons {s z d ds} (block : Whole.Block t s (d :: ds) z js) (h : Language.Trace t g js u) :
    ∃ m v ys, ∃ x : Declaration t s g m v, ∃ rest : Language.Trace t v ys u,
      x.source = d ∧ x.jobs ++ ys = js ∧ HEq (x.trace.append rest) h ∧ Nonempty (Whole.Block t m ds z ys) := by
  cases block with
  | step d act r rest =>
    obtain ⟨v, a, b, eq⟩ := split h
    exact ⟨_, v, _, .atomic d act r a, b, rfl, rfl, heq_of_eq eq, ⟨rest⟩⟩
  | nest span x fresh child rest =>
    obtain ⟨v, a, b, eq⟩ := split h
    refine ⟨_, v, _, .nest span x fresh child a, b, ?_, rfl, heq_of_eq eq, ⟨rest⟩⟩
    simp only [Declaration.source, Whole.Block.erase_eq]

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
