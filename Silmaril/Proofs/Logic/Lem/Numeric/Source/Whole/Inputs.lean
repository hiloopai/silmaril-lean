module

public import Silmaril.Logic.Lem.Numeric.Source.Whole.Inputs.Defs

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Whole.Proofs
open Core (Interpretation Hom TypeModel Model)
open Elaboration (World Extension Key Scope Publication Job bindingRhs publicNames)
open Development (installs runtime freshReference InstallPolicy follow)
open Reconstruction.Whole (Contract Installation Plan)
open Shallow (FamilyValue)
open Development (inclusion inclusion_hom runtime_reduct join)
open Elaboration (mapFamilies_lookup)

theorem fresh_at (k : Key) : ReferenceFamilyAt freshReference k := by
  intro w p g _ N h
  obtain ⟨eq, table⟩ := h.1
  cases N with | mk T a =>
    cases eq
    exact congrArg (fun m => (Interpretation.mk w.types m).reduct g.hom)
      table.symm

theorem pinned_at (k : Key) : ReferenceFamilyAt Development.pinned k := by
  intro w p g _ N h
  change N = join (runtime w) p.reference ∧ _ at h
  rw [h.1]
  rfl

variable {w v : World} {k : Key} {P : InstallPolicy}

theorem introduced (e : Extension w v) (old : w.familyAt k = none) {g : Family v.frag}
    (found : v.familyAt k = some g) (ref : ReferenceFamilyAt P k) :
    installs e = true ∧ ∀ C N, N ∈ (follow P e C).admitted → N.reduct g.hom = (runtime v).reduct g.hom := by
  induction e with
  | id | note | replace => cases old.symm.trans found
  | add =>
    unfold World.familyAt at old
    simp [World.familyAt, World.extend, mapFamilies_lookup, old] at found
  | install u p _ =>
    unfold World.familyAt at old
    simp [World.familyAt, World.install, World.batch, List.lookup_append, mapFamilies_lookup, old] at found
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp found
    refine ⟨rfl, fun C N h => ?_⟩
    have allowed := ((Set.ext_iff.mp (C.admitted_extend Hom.left (P p)) N).mp h).2
    exact (ref p x hx N allowed).trans
      (congrArg (fun m => (Interpretation.mk u.types m).reduct x.hom) p.correct.symm)
  | @comp u y z pre post ih jh =>
    cases mid : y.familyAt k with
    | none =>
      obtain ⟨yes, law⟩ := jh mid found
      exact ⟨by simp [installs, yes], fun C N h => law (follow P pre C) N h⟩
    | some x =>
      obtain ⟨yes, law⟩ := ih old mid
      cases Option.some.inj (found.symm.trans (post.family mid))
      refine ⟨by simp [installs, yes], ?_⟩
      intro C N ok
      have allowed := ((inclusion P post (follow P pre C)).reduct ⟨N, ok⟩).property
      change N.reduct (inclusion P post (follow P pre C)).hom ∈ (follow P pre C).admitted at allowed
      rw [inclusion_hom] at allowed
      exact (law C _ allowed).trans (congrArg (fun A : Interpretation y.frag => A.reduct x.hom)
        (runtime_reduct post).symm)

variable {s : Scope} {T : TypeModel}
variable {x : String} {b : Surface.Binding Surface.Expr} {rhs : Surface.Expr}
    (g : Binding T s x b rhs v.frame w.frame) (ys : g.Forest)

private theorem transport {F G : Core.Fragment} (N : Interpretation F)
    (m : @Model T F) (q : Hom G F) (equal : N.reduct q = (Interpretation.mk T m).reduct q) :
    ∃ h : N.types = T, @Model.reduct T _ _ q (h ▸ N.terms) = @Model.reduct T _ _ q m := by
  cases N with | mk D n =>
    cases congrArg Interpretation.types equal
    exact ⟨rfl, eq_of_heq (Interpretation.mk.inj equal).2⟩

private theorem rec_same {D E : TypeModel} {F G : Core.Fragment} (e : D = E) (q : Hom F G)
    {m n : @Model D G} (h : @Model.reduct D _ _ q m = @Model.reduct D _ _ q n) :
    @Model.reduct E _ _ q (e ▸ m) = @Model.reduct E _ _ q (e ▸ n) := by cases e; exact h

private theorem fixedValue {k : Key} {sig : Signature} (z : Export T v.frame k sig)
    (N : Interpretation v.frag) (h : N.reduct z.hom = (runtime v).reduct z.hom) :
    ∃ e : N.types = v.types, z.value (e ▸ N.terms : @Model v.types v.frag) = z.value v.runtime := by
  obtain ⟨e, same⟩ := transport N v.runtime z.hom h
  refine ⟨e, ?_⟩
  exact congrArg (sig.scheme.valuesEquiv _) (rec_same z.types z.hom same)

theorem reference_iff {P : InstallPolicy} (ref : ReferenceFamilyAt P (s.key x))
    (old : w.familyAt (s.key x) = none) (h : g.Matches ys)
    (f : Extension w v) (C₀ : Development.Contract w.frag)
    (N : Interpretation v.frag) (ok : N ∈ (follow P f C₀).admitted) :
    ∃ e : N.types = v.types,
      let M := @Model.reduct w.types _ _ f.hom ((e.trans f.types_eq) ▸ N.terms)
      g.Computes ys M (e ▸ N.terms : @Model v.types v.frag) ↔ g.value ys M = g.value ys w.runtime := by
  obtain ⟨e, same⟩ := fixedValue g.output N ((introduced f old g.output.found ref).2 C₀ N ok)
  exact ⟨e, fun eq => eq.symm.trans (same.trans h), fun eq => (same.trans h).trans eq.symm⟩

section
variable {t : Surface.Target} {ss : Elaboration.Sources} (d : Standard.Linked t ss)

private theorem terms_eq {D E : TypeModel} {F G : Core.Fragment} (m : @Model D F)
    {a b : Hom G F} (e : D = E)
    (h : @Model.reduct E _ _ a (e ▸ m) = @Model.reduct E _ _ b (e ▸ m)) :
    (Interpretation.mk D m).reduct a = (Interpretation.mk D m).reduct b := by
  cases e
  exact congrArg (Interpretation.mk D) h

theorem forwarded_at {s l ts binding pub x rhs path}
    (job : Job.install s ⟨l, .value (.plain ts binding)⟩ pub ∈ d.development.files.jobs)
    (family : pub.families ≠ []) (shape : bindingRhs binding = some (x, rhs))
    (unsigned : s.familySpecs.lookup x.val = none) (bare : (Adapter.freeParams rhs).sizes = [])
    (key : (publicNames d.development.exports).Resolves path (s.key x.val)) :
    ∃ (sig : Source.Signature) (u : Adapter.Forward d.development.world.frame s.visible rhs.val sig)
      (v : FamilyValue d.development path sig.profile),
      Populated sig ∧ v.key = s.key x.val ∧ u.key ≠ v.key ∧
      ∀ (P : Development.InstallPolicy), ReferenceFamilyAt P u.key → ReferenceFamilyAt P v.key →
        ∀ C (N : (Development.linked d.development P C).Model),
          N.val.reduct v.hom = N.val.reduct u.hom := by
  obtain ⟨sig, u, v, inh, resolved, ne, same⟩ := forwarded d job family shape unsigned bare key
  refine ⟨sig, u, v, inh, resolved, ne, ?_⟩
  intro P old new C N
  let w := d.development.world
  let hd := d.development.files.extension.types_eq.trans d.prepared.vectors.symm
  have both : (runtime w).reduct v.hom = (runtime w).reduct u.hom :=
    terms_eq w.runtime hd ((sig.scheme.valuesEquiv _).injective same)
  have first := (introduced d.development.files.extension rfl u.found old).2 C N.val N.property
  have second := (introduced d.development.files.extension rfl v.found new).2 C N.val N.property
  exact second.trans (both.trans first.symm)

end

variable {t : Surface.Target} {d : Surface.Decl} {p : Publication} {f : Extension w v}

theorem matches_of_models {C} {i : Installation C f s d p} (h : Models t T i (runtime v)) :
    Matches t T i := by
  obtain ⟨eq, law, src, yes⟩ := h
  exact ⟨f.runtime_reduct, law, src, f.runtime_reduct ▸ yes⟩

theorem promise_of_contract (i : Installation (contract t T) f s d p) (h : Promise d p) :
    Matches t T i := by
  obtain ⟨plan, ⟨law, src⟩, ys⟩ := i
  refine ⟨f.runtime_reduct, law, src, ?_⟩
  obtain ⟨x, ascii, ty, sig, orig, hp, hs⟩ := h
  cases src <;> cases orig
  exact ⟨sig, hp, hs⟩

end Silmaril.Logic.Lem.Numeric.Source.Whole.Proofs
