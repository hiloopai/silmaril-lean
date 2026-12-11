module

public import Silmaril.Logic.Lem.Directives.Family.Whole.Defs
public import Silmaril.Logic.Lem.Directives.Family.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Meaning

import Silmaril.Proofs.Logic.Lem.Directives.Family.Whole.Models
import Silmaril.Proofs.Logic.Lem.Directives.Family.Whole.Matching

/-! # Exact source and target obligations of metadata-only pattern families -/

public section
namespace Silmaril.Logic.Lem.Directives.Family
open Core
open Elaboration (World Extension Scope Publication)
variable {w v : World} {t : Surface.Target} {s : Scope} {d : Surface.Decl} {pub : Publication}
    {e : Extension w v}

theorem covered_iff :
    Reconstruction.Whole.Covered (contract t) e s d pub ↔ pub = {} ∧
      (⟨v, e⟩ : Σ v, Extension w v) = ⟨w, .id w⟩ ∧
      (check w.lookup s.visible t d.span d.val).toOption.isSome :=
  (Reconstruction.Whole.covered_iff e).trans
    ⟨fun ⟨i⟩ => i.authorized, fun ⟨p, step, ok⟩ => ⟨installation p step ok⟩⟩

/-- A return from the family component, even at a larger policy. This does not
assert that the linker gave this component priority. -/
theorem adapter_iff {D r} (inc : Elaboration.Component (rules t) r D)
    (hr : w.rules = some r) (hd : w.types = D)
    (go : (ps : List String) → Elaboration.Recur w s.visible ps) (i : Elaboration.CheckedInstallation w s d pub) :
    (adapter t D r inc).installStep w hr hd s d pub go = some (.ok i) ↔
      Reconstruction.Whole.Covered (contract t) i.extension s d pub :=
  Proofs.adapter_iff inc hr hd go i

variable (i : Reconstruction.Whole.Installation (contract t) e s d pub)

include i in
theorem assigns_nothing : Development.installs e = false :=
  congrArg (fun x : Σ v, Extension w v => Development.installs x.2) i.authorized.2.1

include i in
theorem bijective (P : Development.InstallPolicy) (C : Development.Contract w.frag) :
    Function.Bijective (Development.inclusion P e C).reduct :=
  Development.no_install_bijective P e C (assigns_nothing i)

universe U V
open Silmaril.Inst (Comorphism)
open Development Development.Target
open Standard.VerifiedTargets (Imports includeImports restore)
open CrossTarget.Scheduled (Site sites)
variable {B : Silmaril.Inst.Institution.{U, V, 0, 0, 1}} {c : Comorphism Core.institution B}
  {F G : Fragment} {get : Reconstruction.Expression.Lookup F} {ns : Elaboration.Namespace} {src : Surface.DeclNode}
  (q : Checked t get ns src) (f : Hom F G) (E : EquationCompiler c)

/-- All case rows plus the residual constructor and default tests characterize realization. -/
theorem Checked.obligations_iff (X : B.Mod (c.sig G)) :
    q.Obligations f E X ↔ q.Uniform ((c.mod G X).reduct f) :=
  Proofs.obligations_iff q f E X

variable {reg : Elaboration.Registry} {fs : List Surface.File} (b : Elaboration.Build t reg w fs)

/-- Recover the installation law in each solution with the designated primitive inputs. -/
theorem law_iff (X : B.Mod (c.sig b.world.frag))
    (hs : E.Solves b.files.extension X)
    (hi : (c.mod _ X).reduct (includeImports b.files.extension) =
      (runtime b.world).reduct (includeImports b.files.extension))
    {a : Site b.world} (i : AtSite t a) :
    law t i ↔ (certificate i).Obligations a.through.hom E X :=
  Proofs.law_iff E b X hs hi i

/-- One common model for all selected family jobs, even with unrelated adapters
in the link. This condition includes successful checking at each site. -/
theorem joint_iff (cover : c.ModelExpansive) :
    (∀ a ∈ sites b.files, (a.decl.val matches .directive (.patternMatch ..)) →
      ∃ i : AtSite t a, law t i) ↔
    ∃ X : B.Mod (c.sig b.world.frag), E.Solves b.files.extension X ∧
      (c.mod _ X).reduct (includeImports b.files.extension) =
        (runtime b.world).reduct (includeImports b.files.extension) ∧
      ∀ a ∈ sites b.files, (a.decl.val matches .directive (.patternMatch ..)) →
        ∃ i : AtSite t a, (certificate i).Obligations a.through.hom E X :=
  Proofs.joint_iff E b cover

/-- For any fixed primitive table, test permission and every family in the
unique reconstruction. Admission includes all ordinary definition equations. -/
theorem inputs_iff (cover : c.ModelExpansive) (P : InstallPolicy) (C : Development.Contract w.frag)
    (I : Interpretation (Imports b.files.extension)) :
    (∃ X : B.Mod (c.sig b.world.frag), c.mod _ X ∈ (follow P b.files.extension C).admitted ∧
      (c.mod _ X).reduct (includeImports b.files.extension) = I ∧
      ∀ a ∈ sites b.files, (a.decl.val matches .directive (.patternMatch ..)) →
        ∃ i : AtSite t a, (certificate i).Obligations a.through.hom E X) ↔
    permitted P b.files.extension C I ∧
      ∀ a ∈ sites b.files, (a.decl.val matches .directive (.patternMatch ..)) →
        ∃ i : AtSite t a, (certificate i).Uniform ((restore b.files.extension I).reduct a.through.hom) :=
  Proofs.inputs_iff E b cover P C I

/-- With other primitive inputs check exactly the reachable interpretations.
This universal test does not imply existence of an admitted interpretation. -/
theorem site_iff (cover : c.ModelExpansive) {a : Site b.world} (i : AtSite t a)
    {pre} (cut : Standard.Denotation.Cut b.files.extension pre a.through)
    (P : InstallPolicy) (C : Development.Contract w.frag) :
    (∀ X : B.Mod (c.sig b.world.frag), E.Solves b.files.extension X →
      permitted P b.files.extension C ((c.mod _ X).reduct (includeImports b.files.extension)) →
      (certificate i).Obligations a.through.hom E X) ↔
      ∀ A ∈ (reachable P a.through (follow P pre C)).admitted, (certificate i).Uniform A := by
  simp only [Checked.obligations_iff]
  exact E.site_iff cover P C cut _

/-- Which particular preceding interpretations have a permitted expansion
solving the whole link and realizing this family? -/
theorem site_expansion_iff (cover : c.ModelExpansive) {a : Site b.world} (i : AtSite t a)
    {pre} (cut : Standard.Denotation.Cut b.files.extension pre a.through)
    (P : InstallPolicy) (C : Development.Contract w.frag) (A : Interpretation a.before.frag) :
    (∃ X : B.Mod (c.sig b.world.frag), E.Solves b.files.extension X ∧
      permitted P b.files.extension C ((c.mod _ X).reduct (includeImports b.files.extension)) ∧
      (c.mod _ X).reduct a.through.hom = A ∧ (certificate i).Obligations a.through.hom E X) ↔
      A ∈ (reachable P a.through (follow P pre C)).admitted ∧ (certificate i).Uniform A :=
  Proofs.site_expansion_iff E b cover i cut P C A

/-- Under the family-only policy there are no expression hooks. Every
ordinary expression has a matching original tree. The remaining conditions
are exactly the checked installations and their realization laws. -/
theorem ready_iff (pol : w.rules = some (rules t)) :
    Reconstruction.Whole.ChainReady (alignment t) (Reconstruction.eraseBuild b).chain ↔
      ∀ a ∈ sites b.files, (a.decl.val matches .directive (.patternMatch ..)) → ∃ i : AtSite t a, law t i :=
  Proofs.ready_iff b pol

/-- For a family-only build, a matching typed tree of the original batch
exists precisely when one target model with the actual imported table
satisfies all the defining and family obligations. Claims stay goals. -/
theorem batch_iff (pol : w.rules = some (rules t)) (cover : c.ModelExpansive) :
    (∃ x : Reconstruction.Whole.BatchTree (profile t) t fs (Reconstruction.eraseBuild b),
      x.Matches (alignment t)) ↔
    ∃ X : B.Mod (c.sig b.world.frag), E.Solves b.files.extension X ∧
      (c.mod _ X).reduct (includeImports b.files.extension) =
        (runtime b.world).reduct (includeImports b.files.extension) ∧
      ∀ a ∈ sites b.files, (a.decl.val matches .directive (.patternMatch ..)) →
        ∃ i : AtSite t a, (certificate i).Obligations a.through.hom E X :=
  (Reconstruction.Whole.build_ready_iff b).symm.trans ((ready_iff b pol).trans (joint_iff E b cover))

/-- Every selected claim, universally closed over its locals and type parameters.
Truth in the same solution is equivalent to evaluating the chosen original
trees with the usual data and list operations. -/
theorem goals_iff (enabled : w.rules.isSome)
    (x : Reconstruction.Whole.BatchTree (profile t) t fs (Reconstruction.eraseBuild b))
    (h : x.Matches (alignment t))
    (X : B.Mod (c.sig b.world.frag)) (hs : E.Solves b.files.extension X)
    (hi : (c.mod _ X).reduct (includeImports b.files.extension) =
      (runtime b.world).reduct (includeImports b.files.extension)) :
    (∀ row ∈ goals c b, (B.I.obj _).Sat X row.2) ↔
      ∀ g ∈ Reconstruction.Whole.goals b x h,
        g.Holds (runtime g.claim.origin) (fun _ => Reconstruction.Expression.noForms) :=
  Proofs.goals_iff E b enabled x h X hs hi

end Silmaril.Logic.Lem.Directives.Family
