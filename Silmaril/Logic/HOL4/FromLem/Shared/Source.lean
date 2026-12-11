module

public import Silmaril.Logic.HOL4.FromLem.Shared.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Meaning
public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Thms

/-! # Reading the joint judgments on the original lexical source trees -/

@[expose] public section
namespace Silmaril.Logic.HOL4.FromLem.Shared
open Lem
open Lem.ToHOL.Shared (Goal entries goalSite)
open Lem.Reconstruction

variable {O : TypeOps} {B : Library O} {S : Signature O}
variable {t reg w fs} {b : Elaboration.Build t reg w fs} (L : Scope b B S)
  {p : Whole.Profile} {a : Whole.Alignment p}
  (x : Whole.BatchTree p t fs (eraseBuild b)) (h : x.Matches a)

def original (y : {y // y ∈ Whole.goals b x h}) : Goal b :=
  ⟨y.val.claim, Whole.goals_eq b x h ▸ List.mem_map_of_mem y.property⟩

private theorem attachMap {α β γ : Type _} {ys : List α} {zs : List β} {f : α → β} (e : ys.map f = zs)
    (g : {z // z ∈ zs} → γ) : zs.attach.map g = ys.attach.map (fun y => g ⟨f y.val, e ▸ List.mem_map_of_mem y.property⟩) := by
  subst zs; apply List.ext_getElem (by simp)
  intro j u v; simp only [List.getElem_map, List.getElem_attach]

/-- One native schema per original tree, in order, with the full job label. -/
theorem original_goals : (compile L).goals = (Whole.goals b x h).attach.map
    (fun y => (y.val.claim.job, schema L (goalSite b (original x h y)))) := by
  rw [goals_eq]
  exact attachMap (Whole.goals_eq b x h) _

variable {P : Development.InstallPolicy} {C : Development.Contract w.frag} {L}
  {V : Parameters B (ToHOL.Shared.Schema.width (entries b))} (A : Joint P C L V)
  (y : {y // y ∈ Whole.goals b x h})

/-- The meaning of each extra form and of the lexical basis needs
evidence in the actual reduct. Simple erasure of syntax is insufficient. -/
theorem original_iff (μ : y.val.Meaning A.read.val.types)
    (law : y.val.Realized (A.read.val.reduct y.val.claim.extension.hom) μ) :
    (jointRoom P C L V).Sat A (conclusion L V (original x h y)) ↔
      y.val.Holds (A.read.val.reduct y.val.claim.extension.hom) μ :=
  ((A.holds_iff (goalSite b (original x h y))).trans (ToHOL.Shared.goal_iff _ _ _)).trans
    (y.val.holds_iff A.read.val μ law)

/-- In a single fitting model every native instance of a true
lexical claim is true. -/
theorem original_instance (X : (Development.linked b P C).Model) (N : Model S)
    (fit : Fits L X.val N) (μ : y.val.Meaning X.val.types)
    (law : y.val.Realized (X.val.reduct y.val.claim.extension.hom) μ)
    (truth : y.val.Holds (X.val.reduct y.val.claim.extension.hom) μ)
    (σ : Fin y.val.claim.sentence.params → Ty O 0) :
    (room S).Sat (.mk N) (sentence L (goalSite b (original x h y)) σ) :=
  preserves_goal L N X fit (original x h y) ((y.val.holds_iff X.val μ law).mpr truth) σ

open Development.Target (permitted permitted_iff)
open Lem.Standard.VerifiedTargets (Imports restore)
open Lem.Standard.Denotation.Whole (Justified Meaning assignment)

variable (L)

/-- Extend an admitted initial model through the actual installations.
Only the input table is unique. For freshReference, fixed initial carriers
suffice for the bijection, even if the initial values vary. -/
theorem initial (W : Parameters B (capacity b)) (bij : Function.Bijective (Development.inclusion P b.files.extension C).reduct)
    (M : (Development.Signature.mk w C).Model)
    (sep : B.Separated) (inj : Function.Injective (fun k => (L k).key)) :
    let e := b.files.extension
    ∃! I : Core.Interpretation (Imports e), permitted P e C I ∧ (restore e I).reduct e.hom = M.val ∧
      ∃ N : Model S, Fits L (restore e I) N ∧ Represents L (restore e I) N ∧ ∀ i : ToHOL.Shared.Site b,
        ((∀ σ, (room S).Sat (.mk N) (sentence L i σ)) ↔ Lem.ToHOL.family.holds (restore e I) i.val.2.source) := by
  obtain ⟨I, ⟨ok, old⟩, uniq⟩ := assignment P _ C bij M
  exact ⟨I, ⟨ok, old, simultaneous L sep inj ⟨_, (permitted_iff P _ C _).mp ok⟩ W⟩,
    fun J e => uniq J ⟨e.1, e.2.1⟩⟩

/-- The meaning certified at an installation and the native values of all
its retained declarations refer to the same intermediate interpretation. -/
theorem installation {R : Meaning p.install} (law : Justified a R b P)
    (X : (Development.linked b P C).Model) (N : Model S) (all : Represents L X.val N)
    (j : CrossTarget.Scheduled.Site b.world) (hj : j ∈ CrossTarget.Scheduled.sites b.files) :
    let M := X.val.reduct j.suffix.hom
    ∃ u : Whole.Installation p.install j.install.extension j.scope j.decl j.pub,
      a.install u ∧ R u M ∧
      ∀ s c (mem : ⟨s, j.suffix.hom s c⟩ ∈ used b) τ,
        HEq ((L ⟨_, mem⟩).read N τ) (M.terms s c (params N.families τ)) := by
  obtain ⟨u, hu, value⟩ := law j hj
  exact ⟨u, hu, value C X, fun _ _ mem τ => all ⟨_, mem⟩ τ⟩

end Silmaril.Logic.HOL4.FromLem.Shared
