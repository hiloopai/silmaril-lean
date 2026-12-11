module

public import Silmaril.Logic.Lem.Numeric.Source.Whole.Inputs.Defs
import Silmaril.Proofs.Logic.Lem.Numeric.Source.Whole.Inputs

/-! # Primitive inputs and source equations for sized installations -/

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Whole
open Core (Interpretation Hom TypeModel Model)
open Elaboration (World Extension Key Scope Publication Job bindingRhs publicNames)
open Development (installs runtime freshReference InstallPolicy follow)
open Reconstruction.Whole (Contract Installation Plan)
open Shallow (FamilyValue)

theorem fresh_at (k : Key) : ReferenceFamilyAt freshReference k := Proofs.fresh_at k

theorem pinned_at (k : Key) : ReferenceFamilyAt Development.pinned k := Proofs.pinned_at k

variable {t : Surface.Target} {T : TypeModel} {w v : World}
  {f : Extension w v} {s : Scope} {d : Surface.Decl} {p : Publication}
  {C : Contract} {i : Installation C f s d p}

/-- Ordinary definitions, replacements and metadata cannot introduce
a new indexed family. This holds even for an empty profile. -/
theorem family_batch {k} (e : Extension w v) (old : w.familyAt k = none)
    {g : Family v.frag} (found : v.familyAt k = some g) : installs e = true :=
  (Proofs.introduced e old found (fresh_at k)).1

/-- Transport the entire primitive interpretation, including invisible
sizes, after arbitrary ordinary definitions and later installations. -/
theorem family_reduct {k P} (e : Extension w v) (old : w.familyAt k = none)
    {g : Family v.frag} (found : v.familyAt k = some g) (ref : ReferenceFamilyAt P k)
    (C₀ : Development.Contract w.frag) (N : Interpretation v.frag) (ok : N ∈ (follow P e C₀).admitted) :
    N.reduct g.hom = (runtime v).reduct g.hom :=
  (Proofs.introduced e old found ref).2 C₀ N ok

theorem Clause.issued {plan : Plan d} {eqn : Equation w.frame v.frame s plan}
    (src : Clause t T w.frame v.frame s d p plan eqn) (f : Extension w v)
    (ys : Forest w.frame s plan) (ok : eqn ys w.runtime v.runtime) :
    Promise d p ∨ installs f = true := by
  cases src with
  | spec _ => obtain ⟨sig, hp, hs⟩ := ok; exact .inl ⟨_, _, _, sig, rfl, hp, hs⟩
  | representation a => exact .inr (family_batch f a.fresh.2.2 a.found)
  | binding g _ _ _ _ free => exact .inr (family_batch f free g.output.found)

/-- At the designated interpretation the semantic check recovers
the original matching certificate, also for a metadata-only promise. -/
theorem runtime_iff (i : Installation (contract t T) f s d p) :
    Promise d p ∨ Models t T i (runtime v) ↔ Matches t T i :=
  ⟨fun h => h.elim (Proofs.promise_of_contract i) Proofs.matches_of_models, fun h => .inr h.models⟩

/-- The meaning of a promise is independent of the carriers. A
pinned batch forces the prepared carriers and the full equation. -/
theorem Matches.admitted (h : Matches t T i) (C₀ : Development.Contract w.frag)
    (N : Interpretation v.frag) (hn : N ∈ (follow Development.pinned f C₀).admitted) :
    Promise d p ∨ Models t T i N := by
  obtain ⟨_, src, eq⟩ := h.2; rcases src.issued f i.trees eq with sig | batch
  · exact .inl sig
  · rw [((Development.installed_models f C₀ batch N).mp hn).2]; exact .inr h.models

variable {x : String} {b : Surface.Binding Surface.Expr} {rhs : Surface.Expr}
    (g : Binding T s x b rhs v.frame w.frame) (ys : g.Forest)

/-- With the output key fixed, compare the very same source trees
at the two incoming tables. This test is both necessary and sufficient. -/
theorem Binding.reference_iff {P : InstallPolicy} (ref : ReferenceFamilyAt P (s.key x))
    (old : w.familyAt (s.key x) = none) (h : g.Matches ys)
    (f : Extension w v) (C₀ : Development.Contract w.frag)
    (N : Interpretation v.frag) (ok : N ∈ (follow P f C₀).admitted) :
    ∃ e : N.types = v.types,
      let M := @Model.reduct w.types _ _ f.hom ((e.trans f.types_eq) ▸ N.terms)
      g.Computes ys M (e ▸ N.terms : @Model v.types v.frag) ↔ g.value ys M = g.value ys w.runtime :=
  Proofs.reference_iff g ys ref old h f C₀ N ok

section
variable {t : Surface.Target} {ss : Elaboration.Sources} (d : Standard.Linked t ss)

/-- In a complete Standard link both keys are fresh over the initial
world. Preserving just these two families suffices for forwarding at
every assignment in every admitted final model. -/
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
          N.val.reduct v.hom = N.val.reduct u.hom :=
  Proofs.forwarded_at d job family shape unsigned bare key

end
end Silmaril.Logic.Lem.Numeric.Source.Whole
