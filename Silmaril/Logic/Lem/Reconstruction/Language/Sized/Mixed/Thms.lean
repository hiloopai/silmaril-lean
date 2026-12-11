module

public import Silmaril.Logic.Lem.Reconstruction.Language.Sized.Mixed.Defs
public import Silmaril.Logic.Lem.Reconstruction.Language.Transitions
import Silmaril.Proofs.Logic.Lem.Reconstruction.Language.Sized.Mixed

/-! # Refinement of a checked mixed history by the same source development -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Sized.Mixed
open Core Elaboration
open Shallow.Sized
variable {t : Surface.Target} {ss : Sources} {b : History.Linked t ss} {I : Language.Basis b.world.types}

variable {w v z : World} {g u : Store} {f : Symbols g w} {xs ys : List Job}
    {r : History.Route xs ys} {a : Language.Trace t g xs u} {c : Code w ys z}
    {qs : List (History.Goal b.world)} {i : Extension z b.world} {out : Symbols u z}

/-- Every fixed body, family origin and suffix occupies its actual position. -/
theorem Visits.sites (h : Visits b I i out f r a c qs) :
    qs.map History.Goal.site = (r.sites c).map (History.Site.map i) :=
  Proofs.sites h

/-- The kept jobs refine the ordinary Whole script, which has no family constructor. -/
theorem Visits.ready (h : Visits b I i out f r a c qs) :
    Whole.Ready (alignment t I) (eraseCode c) :=
  Proofs.ready h

/-- The complete trace includes the sized jobs omitted from that script. -/
theorem Visits.models (h : Visits b I i out f r a c qs) :
    a.Models I (f.read (w.runtimeAt (c.extension.comp i).types_eq.symm))
      (out.read (z.runtimeAt i.types_eq.symm)) (statements b qs) :=
  Proofs.models h

variable {reg exp : Registry} {hooks : Hooks w.rules w.types} {fs : List Surface.File}
    {seed : Option Publication} {last : Symbols u b.world} {c : History.Chain t reg w hooks fs exp b.world}
    {tree : ChainTree ⟨t, seed⟩ reg g c.order exp u}

/-- Model of these source trees with exactly the ordered statements of the scheduled files. -/
theorem Files.models (h : Files b I seed last f c tree) :
    tree.Models I (f.read (w.runtimeAt c.extension.types_eq.symm))
      (last.read b.world.runtime) (statements b c.goals) :=
  Proofs.files h

theorem targets_iff (b : History.Linked t ss) :
    b.Targets ↔ ∀ p ∈ statements b b.files.goals, p.2 := by
  rw [b.targets_iff, statements, List.forall_mem_map]

variable {first : Symbols g (World.start b.policy.rules b.policy.types)}
    {trees : ChainTree ⟨t, seed⟩ [] g b.files.order b.exports u}

/-- Relate the complete parser input and independent file semantics to
the three induced targets at every selected claim, including families. -/
theorem Files.sound (h : Files b I seed last first b.files trees) :
    Parses ⟨t, seed⟩ [] g ss b.exports u ∧
    (development b trees).Models I (first.read ((World.start b.policy.rules b.policy.types).runtimeAt
      b.files.extension.types_eq.symm)) (last.read b.world.runtime) (statements b b.files.goals) ∧
    (b.Targets ↔ ∀ p ∈ statements b b.files.goals, p.2) :=
  ⟨⟨_, b.parsed.property, linked_iff.mpr ⟨development b trees, rfl⟩⟩, h.models, targets_iff b⟩

end Silmaril.Logic.Lem.Reconstruction.Language.Sized.Mixed
