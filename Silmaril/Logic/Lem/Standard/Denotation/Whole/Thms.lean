module

public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Defs
public import Silmaril.Logic.Lem.Library.Lists.Unfoldr.Adapter
import Silmaril.Proofs.Logic.Lem.Standard.Denotation.Whole.Datatypes
import Silmaril.Proofs.Logic.Lem.Standard.Denotation.Whole.External
import Silmaril.Proofs.Logic.Lem.Standard.Denotation.Whole.Policies
import Silmaril.Proofs.Logic.Lem.Standard.Denotation.Whole.Qualified
import Silmaril.Proofs.Logic.Lem.Standard.Denotation.Whole.Sites
import Silmaril.Proofs.Logic.Lem.Standard.Denotation.Whole.Target

/-! # Typed installations, primitive assignments and joint target models -/

public section
namespace Silmaril.Logic.Lem.Standard.Denotation.Whole
open Core Elaboration Development CrossTarget.Scheduled
open Development.Target VerifiedTargets
open Reconstruction.Whole (Covered Alignment ChainReady)

variable {w v z : World} {P : InstallPolicy} {S T : Reconstruction.Whole.Contract}
  {f : Extension w v} {s d p} {R : Meaning S}

/-- A test on reconstructed inputs is exact even for an installer that
interleaves ordinary equations and primitive batches. -/
theorem input_iff (x : Reconstruction.Whole.Installation S f s d p) :
    inputLaw P R x ↔ ∀ C N, N ∈ (follow P f C).admitted → R x N :=
  Proofs.input_iff x R

/-- A job with at least one pinned batch admits precisely the designated
runtime over all initial contracts together. This fails for wrappers. -/
theorem pinned_input_iff (x : Reconstruction.Whole.Installation S f s d p) (batch : installs f = true) :
    inputLaw pinned R x ↔ R x (runtime v) :=
  Proofs.pinned_input_iff x R batch

/-- Composition also works with installation-specific hypotheses. -/
theorem union_iff {Q : Meaning T} (x : Reconstruction.Whole.Installation (S.union T) f s d p) :
    inputLaw P (Meaning.union R Q) x ↔
      (∀ h : S f s d p x.plan, inputLaw P R ⟨x.plan, h, x.trees⟩) ∧
      (∀ h : T f s d p x.plan, inputLaw P Q ⟨x.plan, h, x.trees⟩) :=
  ⟨fun law => ⟨fun h I ok => (law I ok).1 h, fun h I ok => (law I ok).2 h⟩,
   fun both I ok => ⟨fun h => both.1 h I ok, fun h => both.2 h I ok⟩⟩

/-- Overlapping authorizations must both hold on the actual trees. -/
theorem Meaning.Valid.union {Q : Meaning T} (l : R.Valid P) (r : Q.Valid P) : Meaning.Valid (Meaning.union R Q) P :=
  fun x I ok => ⟨fun h => l ⟨x.plan, h, x.trees⟩ I ok, fun h => r ⟨x.plan, h, x.trees⟩ I ok⟩

variable {e : Extension w z} {a : Site z} {pre : Extension w a.before}

/-- Exact image of final models on the inputs of this scheduled job. -/
theorem site_inputs (cut : Cut e pre a.through) (C : Development.Contract w.frag)
    (I : Interpretation (Imports a.install.extension)) :
    (∃ N ∈ (follow P e C).admitted, (N.reduct a.suffix.hom).reduct (includeImports a.install.extension) = I) ↔
      permitted P a.install.extension (follow P pre C) I ∧
        restore a.install.extension I ∈ canExtend P a.suffix Set.univ :=
  Proofs.site_inputs cut C I

/-- With a fixed prefix and suffix the converse tests only inputs
that can extend through the rest of this very link. -/
theorem site_iff (cut : Cut e pre a.through) (C : Development.Contract w.frag)
    (x : Reconstruction.Whole.Installation S a.install.extension a.scope a.decl a.pub) :
    (∀ N ∈ (follow P e C).admitted, R x (N.reduct a.suffix.hom)) ↔
      ∀ I, permitted P a.install.extension (follow P pre C) I →
        restore a.install.extension I ∈ canExtend P a.suffix Set.univ → R x (restore a.install.extension I) :=
  Proofs.site_iff R cut C x

variable {φ : Reconstruction.Whole.Profile} {A : Alignment φ} {t reg fs} {b : Build t reg w fs}

/-- Recover the chosen installation law even in a mixed history. -/
theorem site_ready (h : ChainReady A (Reconstruction.eraseFiles b.files)) (a : Site b.world) (ha : a ∈ sites b.files) :
    ∃ i : Reconstruction.Whole.Installation φ.install a.install.extension a.scope a.decl a.pub, A.install i :=
  Proofs.sites A b.files h a ha

/-- When a batch has only installation jobs, complete positional matching reduces
exactly to certificates at all its sites. Declarations may have many operands. -/
theorem ready_installations_iff (only : b.files.jobs.all (· matches .install ..)) :
    ChainReady A (Reconstruction.eraseFiles b.files) ↔
      ∀ a ∈ sites b.files,
        ∃ x : Reconstruction.Whole.Installation φ.install a.install.extension a.scope a.decl a.pub, A.install x :=
  ⟨site_ready, Proofs.ready_installations A b.files only⟩

/-- A single justified installation needs no coverage assumptions about other jobs. -/
theorem site_admitted (a : Site b.world) (ha : a ∈ sites b.files)
    (x : Reconstruction.Whole.Installation S a.install.extension a.scope a.decl a.pub)
    (law : inputLaw P R x) C (N : (linked b P C).Model) : R x (N.val.reduct a.suffix.hom) := by
  obtain ⟨_, cut⟩ := site_cut b ha
  exact (site_iff cut C x).mpr (fun I ok _ => law I ok.2) N.val N.property

/-- Whole matching fixes the syntax before varying models. The policy
need justify only the installations accepted by this alignment. -/
theorem aligned {R : Meaning φ.install} (h : ChainReady A (Reconstruction.eraseFiles b.files))
    (checks : ∀ {u v} {f : Extension u v} {s d p} (i : Reconstruction.Whole.Installation φ.install f s d p),
      A.install i → inputLaw P R i) : Justified A R b P :=
  Proofs.aligned A b R h checks

/-- Only the evidence actually chosen for this matching batch needs
the input law. Other trees at the same source are unrestricted. -/
theorem matched {R : Meaning φ.install} (x : Reconstruction.Whole.BatchTree φ t fs (Reconstruction.eraseBuild b))
    (h : x.Matches (withInputLaw A R P)) : Justified A R b P := by
  intro a ha
  obtain ⟨u, ok, law⟩ := site_ready ((Reconstruction.Whole.build_ready_iff b).mpr ⟨x, h⟩) a ha
  exact ⟨u, ok, site_admitted a ha u law⟩

/-- A fresh key omitted by the equation compiler has no original saved definition. -/
theorem no_body {k} (e : Extension w z) (free : w.lookup k = none)
    (absent : k ∉ (Development.Target.hol.equations e).map Prod.fst) : z.bodyAt k = none :=
  Proofs.no_body e free absent

theorem fresh_at (k : Key) : ReferenceAt freshReference k := Proofs.fresh_at k

theorem pinned_at (k : Key) : ReferenceAt pinned k := Proofs.pinned_at k

/-- A single fresh-reference batch anywhere in a history fixes the
carriers, even for declarations that introduce no primitives. -/
theorem fresh_types (e : Extension w v) (has : installs e = true)
    (N : Interpretation v.frag) (ok : installations freshReference e N) : v.types = N.types :=
  Proofs.fresh_types e has N ok

theorem fresh_admitted_types (e : Extension w v) (has : installs e = true) (C : Development.Contract w.frag)
    (N : Interpretation v.frag) (hn : N ∈ (follow freshReference e C).admitted) : v.types = N.types :=
  Proofs.fresh_admitted_types e has C N hn

/-- A fresh canonical symbol with no saved definition came from a
primitive batch. Use this transport only with an independent reference law. -/
theorem opaque_value {k sc} (ref : ReferenceAt P k) (e : Extension w z) (C : Development.Contract w.frag)
    {c : z.frag.Const sc} (old : w.lookup k = none) (key : z.lookup k = some ⟨sc, c⟩)
    (absent : z.bodyAt k = none) (N : Interpretation z.frag) (h : N ∈ (follow P e C).admitted) :
    z.types = N.types ∧ HEq (N.terms sc c) (z.runtime sc c) :=
  Proofs.opaque_value ref e C old key absent N h

open Library.Structural
variable {g : Datatype.Adapter.Prepared}

/-- Transport all declared constructor equations to each candidate on the
prepared carriers. No preceding term needs to retain its runtime value. -/
theorem named_datatype (x : Reconstruction.Whole.Installation (Reconstruction.Whole.Datatypes.contract g) f s d p)
    (certificate : Reconstruction.Whole.Datatypes.law g x) (has : installs f = true)
    (named : ∀ ds (a : Datatype.Adapter.Assigned g s ds), d.val = .types ds → p = a.pub → namedConstructors w v a) :
    inputLaw freshReference (datatypeMeaning g) x :=
  Proofs.named_datatype x certificate has named

/-- Pinning an actual batch also transports sized and indexed families. -/
theorem pinned_datatype (x : Reconstruction.Whole.Installation (Reconstruction.Whole.Datatypes.contract g) f s d p)
    (certificate : Reconstruction.Whole.Datatypes.law g x) (has : installs f = true) :
    inputLaw pinned (datatypeMeaning g) x :=
  Proofs.pinned_datatype x certificate has

theorem PreservesDescription.refl (r : Rules) : PreservesDescription r r :=
  fun _ _ _ _ _ _ _ => id

theorem PreservesDescription.trans {r₀ r₁ r₂ : Rules}
    (h : PreservesDescription r₀ r₁) (j : PreservesDescription r₁ r₂) : PreservesDescription r₀ r₂ :=
  fun w s l x ty v path ok => h w s l x ty v path (j w s l x ty v path ok)

/-- The extra rule applies only to a recursive definition. -/
theorem PreservesDescription.unfoldr (r : Rules) :
    PreservesDescription r ((Library.Lists.Unfoldr.rules r.target).union r rfl) :=
  Proofs.unfoldr r

/-- Collection specifications are outside Function_extra, even under
the ordered HOL4 policy and for any supplied implementation. -/
theorem PreservesDescription.collections {D : TypeModel} (lib : Library.Collections.Supply D) (r : Rules) :
    PreservesDescription r ((Library.Collections.rules lib r.target).union r rfl) :=
  Proofs.collections lib r

/-- Use the header and exact allocated layout from Linked.descriptionAt.
The absence test excludes a definition with a coincident runtime value. -/
theorem description_covered (a : Site z) (spec : Description.Specifies a.scope a.decl.val)
    (scope : a.scope.path = ["Function_extra"]) (pub : a.pub = Description.publication)
    (atPlan : Description.AtPlan g z.frame) (opaqueKey : z.bodyAt Description.key = none) :
    Covered (description g) a.install.extension a.scope a.decl a.pub :=
  Proofs.description_covered a spec scope pub atPlan opaqueKey

theorem description_valid (ref : ReferenceAt P Description.key) : Meaning.Valid (descriptionMeaning g) P :=
  fun x => Proofs.description_law ref x

/-- The canonical final symbol denotes mathematical description
at every assignment, even beyond later definitions and installations. -/
theorem description_at (a : Site b.world) (ha : a ∈ sites b.files) (ref : ReferenceAt P Description.key)
    (ok : Covered (description g) a.install.extension a.scope a.decl a.pub)
    C (N : (linked b P C).Model) : Description.AtPlan g (interpreted b.world N.val) := by
  obtain ⟨x⟩ := (Reconstruction.Whole.covered_iff _).mp ok
  obtain ⟨old, layout, h, c, hc, eq⟩ := site_admitted a ha x (description_valid ref x) C N
  exact ⟨old, layout, h, _, a.suffix.lookup hc, eq⟩

/-- Reflect the saved catalogue template along the actual suffix. -/
theorem wrapper_covered {ss k} {d : CrossTarget.Spine t ss} (b : Catalogue d k)
    (pub : b.site.pub = b.op.publication) :
    Covered wrappers b.site.install.extension b.site.scope b.site.decl b.site.pub :=
  Proofs.wrapper_covered b pub

theorem wrapper_valid (P : InstallPolicy) : wrapperMeaning.Valid P := fun x => Proofs.wrapper_law x

/-- Exactly one input symbol can account for this saved wrapper.
Two import maps may differ freely away from that slot. -/
theorem Wrapper.slot_iff (x : Wrapper f s d p) (other : Hom Library.Adapter.fragment w.frag) :
    Stored v x.op.key (s := x.op.scheme) (x.op.body.map (other.comp f.hom)) ↔
      x.imports _ (catalogueSlot x.op) = other _ (catalogueSlot x.op) :=
  Proofs.slot_iff x other

/-- In every admitted model, the canonical final symbol uses the
chosen input of this component. Its independent catalogue specification
therefore holds exactly when that one input realizes the operation. -/
theorem Wrapper.linked {target : Surface.Target} (p : Prepared target) {r}
    (inc : Component p.rules r p.types) (hr : w.rules = some r) (hd : w.types = p.types)
    (a : Site b.world) (job : a ∈ sites b.files)
    (x : Wrapper a.install.extension a.scope a.decl a.pub)
    (chosen : letI := Library.Scalar.types p.types
      x.imports = (libraryHereWith p inc (a.through.rules_eq.symm.trans (b.files.extension.rules_eq.trans hr))
        (a.through.types_eq.symm.trans (b.files.extension.types_eq.trans hd))).hom)
    C (N : (Development.linked b P C).Model) :
    letI := Library.Scalar.types p.types
    let c := a.suffix.hom _ x.sym
    let slot := (libraryHereWith p inc hr hd).hom _ (catalogueSlot x.op)
    b.world.lookup x.op.key = some ⟨x.op.scheme, c⟩ ∧
      N.val.terms _ c = (N.val.reduct b.files.extension.hom).terms _ slot :=
  Proofs.wrapper_linked p inc hr hd a job x chosen C N

/-- Lift the class alignment for any fixed expression profile. Its
operand equations require realization of the profile in the lexical model. -/
theorem qualifiedWith_iff {target : Surface.Target} {r : Rules} {D : TypeModel}
    {inc : Component (Classes.Adapter.rules target) r D} {L : Classes.Reconstruction.Whole.Profile r D}
    (P : InstallPolicy) (i : Reconstruction.Whole.Installation (Classes.Reconstruction.Whole.contractWith inc L) f s d p) :
    inputLaw P (qualifiedMeaningWith inc L) i ↔ Classes.Reconstruction.Whole.lawWith inc L i :=
  Proofs.qualifiedWith_iff P i

/-- This qualified job adds a definition and notes. It has an expansion
under any primitive policy. Exact source matching suffices for every
type and dictionary assignment in every model realizing data and lists. -/
theorem qualified_iff {target : Surface.Target} {r : Rules} {D : TypeModel}
    {inc : Component (Classes.Adapter.rules target) r D} (P : InstallPolicy)
    (i : Reconstruction.Whole.Installation (Classes.Reconstruction.Whole.contract inc) f s d p) :
    inputLaw P (qualifiedMeaning inc) i ↔ Classes.Reconstruction.Whole.law inc i :=
  Proofs.qualified_iff P i

/-- A specification has no written operand. A qualified definition has one. -/
theorem specifications_not_qualified {g : Datatype.Adapter.Prepared} {target : Surface.Target}
    {r : Rules} {D : TypeModel} {inc : Component (Classes.Adapter.rules target) r D}
    {plan : Reconstruction.Whole.Plan d} (h : wrappers.union (description g) f s d p plan) :
    ¬ Classes.Reconstruction.Whole.contract inc f s d p plan :=
  Proofs.specifications_not_qualified h

/-- Every admitted initial model determines one consistent table,
including all freshly allocated primitives, when reduct is bijective. -/
theorem assignment (P : InstallPolicy) (e : Extension w z) (C : Development.Contract w.frag)
    (bij : Function.Bijective (inclusion P e C).reduct) (M : (Development.Signature.mk w C).Model) :
    ∃! I : Interpretation (Imports e), permitted P e C I ∧ (restore e I).reduct e.hom = M.val :=
  Proofs.assignment P e C bij M

/-- On fixed carriers the fresh-reference policy allows arbitrary
variation of earlier terms. No existence premise on the installed table. -/
theorem fresh_assignment (e : Extension w z) (C : Development.Contract w.frag)
    (types : ∀ M ∈ C.admitted, w.types = M.types) (M : (Development.Signature.mk w C).Model) :
    ∃! I : Interpretation (Imports e), permitted freshReference e C I ∧ (restore e I).reduct e.hom = M.val :=
  assignment _ e C (fresh_bijective e C types) M

universe u v
variable {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}} {c : Silmaril.Inst.Comorphism Core.institution B}
  (E : EquationCompiler c) {V : Meaning φ.install}

/-- One target model realizes the entire table and every installation
together. Only the input table is claimed unique. -/
theorem Justified.joint (h : Justified A V b P) (cover : c.ModelExpansive) (C : Development.Contract w.frag)
    (bij : Function.Bijective (inclusion P b.files.extension C).reduct)
    (M : (Development.Signature.mk w C).Model) :
    let e := b.files.extension
    ∃! I : Interpretation (Imports e), permitted P e C I ∧ (restore e I).reduct e.hom = M.val ∧
      ∃ X : B.Mod (c.sig b.world.frag),
        let N : Interpretation b.world.frag := c.mod _ X
        E.Solves e X ∧ N.reduct (includeImports e) = I ∧
        ∀ a ∈ CrossTarget.Scheduled.sites b.files,
          ∃ x : Reconstruction.Whole.Installation φ.install a.install.extension a.scope a.decl a.pub,
            A.install x ∧ V x (N.reduct a.suffix.hom) :=
  Proofs.joint E h cover C bij M

/-- In any model solving the history with permitted inputs, combine
installation meanings with all individually justified source clauses. -/
theorem Justified.target {ss} (d : CrossTarget.Spine t ss) (h : Justified A V d.development P)
    (C : Development.Contract (World.start d.policy d.types).frag) (X : B.Mod (c.sig d.world.frag))
    (history : E.Solves d.development.files.extension X)
    (inputs : permitted P d.development.files.extension C
      ((c.mod _ X).reduct (includeImports d.development.files.extension))) :
    let N : Interpretation d.world.frag := c.mod _ X
    (∀ a ∈ CrossTarget.Scheduled.sites d.development.files,
      ∃ x : Reconstruction.Whole.Installation φ.install a.install.extension a.scope a.decl a.pub,
        A.install x ∧ V x (N.reduct a.suffix.hom)) ∧
    ∀ k (r : Clause d k), r.laws N → r.holds N :=
  Proofs.target E d h C X history inputs

end Silmaril.Logic.Lem.Standard.Denotation.Whole
