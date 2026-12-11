module

public import Silmaril.Logic.Lem.Shallow.Sized.History.Meaning
public import Silmaril.Logic.Lem.Scheduling.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Meaning
import Silmaril.Proofs.Logic.Lem.Shallow.Sized.History

/-! # Complete claim coverage and lexical-to-final soundness -/

public section
namespace Silmaril.Logic.Lem.Shallow.Sized.History
open Elaboration
variable {xs ys : List Job} {w v : World} {t : Surface.Target} {reg out : Registry}
  {hooks : Hooks w.rules w.types} {fs : List Surface.File}

theorem Route.ordinary (r : Route xs ys) : ys = xs.filter (!indexed ·) := Proofs.ordinary r

theorem Route.sites_eq (r : Route xs ys) (c : Code w ys v) :
    (r.sites c).map Site.job = xs.filter Job.isClaim := Proofs.sites r c

/-- Fixed obligations are precisely the ones on the actual compiler run. -/
theorem Route.fixed (r : Route xs ys) (c : Code w ys v) :
    (r.sites c).filterMap Site.ordinary? = c.obligations := Proofs.fixed r c

/-- The common schedule gives dependency order, uniqueness and preservation of all inputs. -/
theorem Chain.schedule (b : Chain t reg w hooks fs out v) :
    Scheduling.Schedule (reg.map Prod.fst) fs b.order := Proofs.schedule b

/-- Positional agreement includes the origin world and suffix homomorphism,
even when a later declaration shadows an earlier spelling. -/
theorem Chain.placed (b : Chain t reg w hooks fs out v) :
    b.goals.map Goal.site = b.sites := Proofs.placed b

/-- Retain the exact order, multiplicity, scope, kind and body of every selected claim. -/
theorem Chain.goals_eq (b : Chain t reg w hooks fs out v) :
    b.goals.map Goal.job = b.jobs.filter Job.isClaim := Proofs.goals b

theorem Chain.original_iff (b : Chain t reg w hooks fs out v) {key kind e} :
    (∃ q ∈ b.goals, ∃ ns, q.job = .claim key ns kind e) ↔
      ∃ path ts n, InSources fs path (.claim kind ts n e) ∧
        key = path ++ [n.val] ∧ selected t (claimTargets kind ts) = true :=
  Proofs.original_iff b

variable {ss : Sources} (b : Linked t ss) (q : Goal b.world)

theorem Linked.found {key} (h : b.lookup key = some q) : q ∈ b.files.goals ∧ q.key = key :=
  ⟨List.mem_of_find?_eq_some h, eq_of_beq (List.find?_some (p := fun x : Goal _ => x.key == key) h)⟩

theorem Goal.curried_eq : q.curried b = q.Holds b := by
  cases q with
  | fixed x => exact curriedOrigin_eq x
  | family x f => exact (x.curriedAt_eq _).trans (propext (x.sourceAt_iff (b.operations f).types).symm)

theorem Goal.viaCurried {P : Prop} (hp : P) (eq : q.curried b = P) : q.Holds b :=
  (q.curried_eq b).mp (eq.mpr hp)

theorem Goal.models_iff :
    Development.runtime b.world ∈ (Core.plain.room b.world.frag).modelsOf (q.sentences b) ↔ q.Holds b :=
  Proofs.models_iff b q

theorem Goal.targets_iff : q.Targets b ↔ q.Holds b :=
  (forall₂_congr fun _ _ => Sized.Claim.targetTruth_iff _ _).trans (q.models_iff b)

/-- Reuse an original Whole reading of a fixed job when its lexical
data, list and expression laws are available. -/
theorem Goal.fixed_source_iff {φ : Reconstruction.Whole.Profile} {A : Reconstruction.Whole.Alignment φ}
    (x : Reconstruction.Whole.GoalTree A b.world) (μ : x.Meaning x.claim.origin.types)
    (law : x.Realized (Development.runtime x.claim.origin) μ) :
    (Goal.fixed x.claim).Targets b ↔ x.Holds (Development.runtime x.claim.origin) μ :=
  ((Goal.fixed x.claim).targets_iff b).trans (x.origin_iff (Development.runtime x.claim.origin) μ law)

theorem Linked.targets_iff : b.Targets ↔ ∀ x ∈ b.files.goals, x.Holds b :=
  forall₂_congr fun x _ => x.targets_iff b

end Silmaril.Logic.Lem.Shallow.Sized.History
