module

public import Silmaril.Logic.Lem.Development.Source.Defs
public import Silmaril.Logic.Lem.Shallow.Thms
import Silmaril.Proofs.Logic.Lem.Development.Source

/-! # Model coverage of linked sources and interpretation of their named claims -/

@[expose] public section

namespace Silmaril.Logic.Lem.Development

open Core
open Elaboration (World Extension Primitives Claim Build Key)

variable {u v : World} (P : InstallPolicy) (e : Extension u v) (C : Contract u.frag)

theorem inclusion_hom : (inclusion P e C).hom = e.hom :=
  Proofs.inclusion_hom P e C

theorem surjective (h : Covers P e C) : Function.Surjective (inclusion P e C).reduct :=
  Proofs.surjective P e C h

theorem stock_no_install (h : u.rules = none) : installs e = false :=
  Proofs.stock_no_install e h

/-- Ordinary definitions uniquely expand even open imports under combined rules. -/
theorem no_install_bijective (h : installs e = false) : Function.Bijective (inclusion P e C).reduct :=
  Proofs.no_install_bijective P e C h

theorem stock_bijective (h : u.rules = none) : Function.Bijective (inclusion P e C).reduct :=
  no_install_bijective P e C (stock_no_install e h)

theorem stock_models (h : u.rules = none) (base : C.admitted = Set.range (generic u)) :
    (follow P e C).admitted = Set.range (generic v) :=
  Proofs.stock_models P e C h base

theorem runtime_reduct : (runtime v).reduct e.hom = runtime u :=
  Proofs.runtime_reduct e

/-- The designated runtime expands precisely when the initial contract admits it. -/
theorem runtime_admitted : runtime v ∈ (follow pinned e C).admitted ↔ runtime u ∈ C.admitted :=
  Proofs.runtime_admitted e C

/-- After any pinned installation, the final model class is a singleton
or empty, according to the starting contract. -/
theorem installed_models (yes : installs e = true) (N : Interpretation v.frag) :
    N ∈ (follow pinned e C).admitted ↔ runtime u ∈ C.admitted ∧ N = runtime v :=
  Proofs.installed_models e C yes N

theorem pinned_injective : Function.Injective (inclusion pinned e C).reduct :=
  Proofs.pinned_injective e C

/-- Exact coverage across a history with any number of pinned installations. -/
theorem pinned_range (M : (Signature.mk u C).Model) :
    M ∈ Set.range (inclusion pinned e C).reduct ↔ installs e = false ∨ M.val = runtime u :=
  Proofs.pinned_range e C M

theorem pinned_bijective_iff : Function.Bijective (inclusion pinned e C).reduct ↔
    installs e = false ∨ C.admitted ⊆ {runtime u} :=
  Proofs.pinned_bijective_iff e C

theorem pinned_models (base : C.admitted = {runtime u}) :
    (follow pinned e C).admitted = {runtime v} :=
  Proofs.pinned_models e C base

/-- In the designated runtime even adapter installations expand uniquely. -/
theorem pinned_bijective (base : C.admitted = {runtime u}) :
    Function.Bijective (inclusion pinned e C).reduct :=
  (pinned_bijective_iff e C).mpr (.inr base.subset)

theorem no_laws {F : Fragment} (A : Set (Interpretation F)) :
    (Contract.mk A ∅).admitted = A :=
  Set.ext fun _ => ⟨And.left, fun h => ⟨h, fun _ he => he.elim⟩⟩

variable {t : Surface.Target} {fs : List Surface.File} {reg : Elaboration.Registry}
  {r : Elaboration.Rules} {I : TypeModel}

/-- A saved expansion is certified at the designated runtime. On a wider
contract, check this same equation on its admitted models before inlining. -/
theorem saved_holds {k : Key} (b : Elaboration.SavedBody u.runtime u.lookup k) :
    Lem.ToHOL.family.holds (runtime u) (Lem.ToHOL.equation (Indreln.Binders.global b.sym) b.term) :=
  (body_equation_iff (runtime u) b.sym b.term).mpr b.agrees

/-- Pinning an installation covers only the designated old runtime. -/
theorem pinned_image (p : Primitives u) :
    Interpretation.reduct Hom.left '' (C.extend Hom.left (pinned p)).admitted =
      C.admitted ∩ {runtime u} := by
  erw [C.reduct_image, pinned, no_laws, Set.image_singleton]
  rfl

/-- An old resolved definition survives every subsequent installation or
definition. The conclusion uses the original scheme and body, at every
assignment in the reduct of the final interpretation. -/
theorem after_definition {k : Key} {s : Scheme} (t : Elaboration.Body u.frag s)
    (tail : Extension (u.extend k s t) v)
    (N : (Signature.mk v (follow P tail (C.define (Elaboration.define t)))).Model) :
    v.lookup k = some ⟨s, tail.hom s (.inr .fresh)⟩ ∧
      (letI := N.val.types
       N.val.terms s (tail.hom s (.inr .fresh)) =
         (Elaboration.define t).model (N.val.terms.reduct (Hom.left.comp tail.hom)) s .fresh) :=
  Proofs.after_definition P C t tail N

/-- Every ordinary definition job of the actual linked files contributes
the checked source equation, under its final name and linkage. -/
theorem presents (a : Build t reg u fs) {k : Key} {ns : Elaboration.Namespace}
    {spec : Option Elaboration.Signature} {rhs : Surface.Expr}
    (h : Elaboration.Job.definition k ns spec rhs ∈ a.files.jobs) :
    Presents (linked a P C) k ns spec rhs :=
  Proofs.presents P C a.files h

theorem assertion_map (p : Claim u) :
    assertion (p.map e) = (assertion p).map (inclusion P e C).hom := by
  rw [inclusion_hom]
  exact congrArg Term.close (Term.map_comp _ _ _)

theorem append_contract {gs : List Surface.File} (a : Build t reg u fs)
    (b : Build t a.exports a.world gs) :
    (linked (a.append b) P C).contract = (linked b P (linked a P C).contract).contract :=
  Proofs.append_contract P a.files b.files C

theorem closed_models (a : Elaboration.Development t fs) :
    (closed a).contract.admitted = Set.range (generic a.world) :=
  stock_models pinned a.files.extension _ rfl (no_laws _)

theorem adapted_models (a : Elaboration.DevelopmentWith r I fs) :
    (adapted a).contract.admitted = {runtime a.world} :=
  pinned_models a.files.extension _ (no_laws _)

def closedModel (a : Elaboration.Development t fs) (I : TypeModel) : (closed a).Model :=
  ⟨generic a.world I, (closed_models a).symm ▸ Set.mem_range_self I⟩

def adaptedModel (a : Elaboration.DevelopmentWith r I fs) : (adapted a).Model :=
  ⟨runtime a.world, (adapted_models a).symm ▸ Set.mem_singleton _⟩

/-- A successful lookup has an active source origin in the supplied files. -/
theorem named_origin (a : Build t reg u fs) {k : Key} {s : Sentence a.world.frag}
    (h : named a k = some s) :
    ∃ c : Claim a.world, a.claim? k = some c ∧ assertion c = s ∧
      ∃ path ts n, Elaboration.InSources fs path (.claim c.kind ts n c.source) ∧
        k = path ++ [n.val] ∧ Elaboration.selected t (Elaboration.claimTargets c.kind ts) = true := by
  obtain ⟨c, hc, eq⟩ := Option.map_eq_some_iff.mp h
  exact ⟨c, hc, eq, (Shallow.NamedClaim.mk c hc).origin⟩

theorem assertion_iff (p : Claim v) (N : Interpretation v.frag) :
    (assertion p).holds N ↔ @Term.value _ N.types _ _ N.terms p.term Fin.elim0 = true :=
  Proofs.assertion_iff p N

/-- In the stock development, validity also quantifies over nominal interpretations. -/
theorem closed_sentence (a : Elaboration.Development t fs) (p : Sentence a.world.frag) :
    (plain.room (closed a)).Entails ∅ p ↔ ∀ D, p.holds (generic a.world D) :=
  ⟨fun h D => h (closedModel a D) (fun _ hp => hp.elim),
   fun h M _ => show p.holds M.val from
     (((Set.ext_iff.mp (closed_models a) M.val).mp M.property).elim fun D eq => eq ▸ h D)⟩

theorem adapted_sentence (a : Elaboration.DevelopmentWith r I fs) (p : Sentence a.world.frag) :
    (plain.room (adapted a)).Entails ∅ p ↔ p.holds (runtime a.world) :=
  ⟨fun h => h (adaptedModel a) (fun _ hp => hp.elim),
   fun h M _ => show p.holds M.val from
     (Set.mem_singleton_iff.mp ((Set.ext_iff.mp (adapted_models a) M.val).mp M.property)).symm ▸ h⟩

theorem closed_valid (a : Elaboration.Development t fs) (p : Claim a.world) :
    (plain.room (closed a)).Entails ∅ (assertion p) ↔ ∀ I, @Claim.value _ I p = true :=
  (closed_sentence a _).trans (forall_congr' fun D => assertion_iff p (generic a.world D))

theorem adapted_valid (a : Elaboration.DevelopmentWith r I fs) (p : Claim a.world) :
    (plain.room (adapted a)).Entails ∅ (assertion p) ↔ p.run = true :=
  (adapted_sentence a _).trans (assertion_iff p (runtime a.world))

/-- A goal stated by the native Lem notation is exactly a named
institutional assertion in the pinned model. -/
theorem native_iff {a : Elaboration.DevelopmentWith r I fs} {k : Key} (n : Shallow.NamedClaim a k) :
    named a k = some (assertion n.claim) ∧
      (n.Holds ↔ (plain.room (adapted a)).Entails ∅ (assertion n.claim)) :=
  ⟨congrArg (Option.map assertion) n.found, (adapted_valid a n.claim).symm⟩

/-- A native proof or refutation transfers to any room covering the pinned model. -/
theorem native_target_iff {d : Elaboration.DevelopmentWith r I fs} {k : Key}
    (n : Shallow.NamedClaim d k) {R : Institution.Room}
    (c : Institution.Corridor (plain.room (adapted d)) R) (cover : c.ModelExpansive) :
    n.Holds ↔ R.Entails ∅ (c.sen (assertion n.claim)) := by
  have h := ((native_iff n).2).trans (c.entails_map_iff cover ∅ _)
  rw [Set.image_empty] at h
  exact h

/-- Later definitions and installations preserve universal truth in the designated runtime. -/
theorem obligation_origin (q : Elaboration.Obligation v) :
    q.sentence.holds (runtime v) ↔ q.body.sentence.holds (runtime q.origin) := by
  rw [Elaboration.Obligation.sentence, Sentence.holds_map, runtime_reduct]

theorem concrete_iff (q : Claim v) :
    q.obligation.sentence.holds (runtime v) ↔ q.run = true :=
  assertion_iff q (runtime v)

/-- Coverage is needed for reflection. Pinning fixes the nominal interpretation
and imported primitives, while all type and term assignments still vary. -/
theorem obligation_target_iff {d : Elaboration.DevelopmentWith r I fs} {k : Key}
    (q : Shallow.NamedObligation d k) {R : Institution.Room}
    (c : Institution.Corridor (plain.room (adapted d)) R) (cover : c.ModelExpansive) :
    q.Holds ↔ R.Entails ∅ (c.sen q.claim.sentence) := by
  have h := (adapted_sentence d q.claim.sentence).symm.trans (c.entails_map_iff cover ∅ _)
  rw [Set.image_empty] at h
  exact h

/-- A proved observation of the linker's own runtime decides validity at
this key in the pinned model. In particular a false result refutes validity. -/
theorem named_result (a : Elaboration.DevelopmentWith r I fs) {k : Key} {b : Bool}
    (h : (a.claims.map fun c => (c.key, c.run)).lookup k = some b) :
    ∃ p, named a k = some p ∧ ((plain.room (adapted a)).Entails ∅ p ↔ b = true) := by
  rw [Proofs.lookup_run] at h
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨assertion c, congrArg (Option.map assertion) hc, adapted_valid a c⟩

theorem certificate (S : Signature) {ps : List (Claim S.world)} {p : Claim S.world}
    (h : Elaboration.Certificate ps p) :
    (plain.room S).Entails {q | q ∈ (ps.map Claim.term).map Term.close} (assertion p) :=
  fun N hp => h.entails N.val hp

end Silmaril.Logic.Lem.Development
