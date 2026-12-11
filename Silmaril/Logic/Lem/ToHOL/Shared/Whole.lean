module

public import Silmaril.Logic.Lem.ToHOL.Shared.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Checked
public import Silmaril.Logic.Lem.Reconstruction.Whole.Meaning
public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Thms

/-! # Source meanings in one shared HOL signature -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToHOL.Shared.Whole
open Core
open Reconstruction.Whole (Certificate Profile Alignment ReaderAt goals)
open Development (linked InstallPolicy Contract)
open Development.Target (permitted)
open Standard.VerifiedTargets (Imports restore)

variable {t reg w fs} {b : Elaboration.Build t reg w fs}
  {φ : Profile} {A : Alignment φ} {r D} {R : ReaderAt A r D} (u : Certificate R b)

/-- Select a goal tree from the successful traversal, before choosing a model. -/
abbrev Reading := {x // x ∈ goals b u.tree u.matches}

/-- Keep the obligation, including its imports and type context. -/
def job (x : Reading u) : Goal b :=
  ⟨x.val.claim, (Reconstruction.Whole.goals_eq b u.tree u.matches) ▸ List.mem_map_of_mem x.property⟩

/-- Every selected obligation occurs, even when claim names repeat. -/
theorem covers : Function.Surjective (job u) := by
  intro q
  obtain ⟨x, h, eq⟩ := List.mem_map.mp
    ((congrArg (q.val ∈ ·) (Reconstruction.Whole.goals_eq b u.tree u.matches)).mpr q.property)
  exact ⟨⟨x, h⟩, Subtype.ext eq⟩

variable {xs : List (Entry b.world.frag)} (inc : entries b ⊆ xs)
  [DecidableEq (Ref b.world.frag (Schema.width xs))]

/-- All rows use the same model at each pointed assignment. The source
operations are interpreted on the reduct to the original claim site. -/
theorem shallow_iff (I : Interpretation (Imports b.files.extension)) (x : Reading u)
    (μ : x.val.Meaning I.types)
    (law : x.val.Realized ((restore b.files.extension I).reduct x.val.claim.extension.hom) μ) :
    (∀ δ, (Schema.sequent xs (Schema.goal inc (job u x))).shallow (Schema.project I δ)) ↔
      x.val.Holds ((restore b.files.extension I).reduct x.val.claim.extension.hom) μ :=
  (forall_congr' (fun _ => (Institution.Metatheory.HOL.sat_iff_shallow _ _).symm)).trans
    ((Schema.goal_iff inc I (job u x)).trans (x.val.holds_iff (restore b.files.extension I) μ law))

variable (P : InstallPolicy) (C : Contract w.frag)
  (μ : ∀ I : Interpretation (Imports b.files.extension), permitted P b.files.extension C I →
    (x : Reading u) → x.val.Meaning I.types)
  (ps : Set (Reading u)) (q : Reading u)

/-- Project consequence using the source operations encountered in the
selected premises and conclusion. Each permitted input restores one model
for all these claims. The projection uses no target-specific assumptions. -/
theorem inputs_iff_of_local
    (law : ∀ I ok, ∀ x ∈ insert q ps,
      x.val.LocallyRealized ((restore b.files.extension I).reduct x.val.claim.extension.hom) (μ I ok x)) :
    (Development.plain.room (linked b P C)).Entails
      ((fun i => i.val.sentence) '' (job u '' ps)) (job u q).val.sentence ↔
      ∀ I ok, (∀ x ∈ ps, x.val.Holds ((restore b.files.extension I).reduct x.val.claim.extension.hom) (μ I ok x)) →
        q.val.Holds ((restore b.files.extension I).reduct q.val.claim.extension.hom) (μ I ok q) := by
  refine (Shared.inputs_iff b P C _ _).trans (forall_congr' fun I => forall_congr' fun ok => ?_)
  have h (x : Reading u) (hx : x ∈ insert q ps) := x.val.holds_iff_of_local _ _ (law I ok x hx)
  exact imp_congr (Set.forall_mem_image.trans (forall₂_congr (fun i hi => h i (.inr hi)))) (h q (.inl rfl))

/-- Only the premises and conclusion need source realization. Each
input may change both the carriers and the interpretation of forms. -/
theorem inputs_iff
    (law : ∀ I ok, ∀ x ∈ insert q ps,
      x.val.Realized ((restore b.files.extension I).reduct x.val.claim.extension.hom) (μ I ok x)) :
    (Development.plain.room (linked b P C)).Entails
      ((fun i => i.val.sentence) '' (job u '' ps)) (job u q).val.sentence ↔
      ∀ I ok, (∀ x ∈ ps, x.val.Holds ((restore b.files.extension I).reduct x.val.claim.extension.hom) (μ I ok x)) →
        q.val.Holds ((restore b.files.extension I).reduct q.val.claim.extension.hom) (μ I ok q) :=
  inputs_iff_of_local u P C μ ps q (fun I ok x hx => (law I ok x hx).toLocal)

open Standard.Denotation.Whole (Justified Meaning)
open CrossTarget.Scheduled (sites)

/-- The same installation evidence works for all permitted inputs. Every
retained slot from its output reads the instance in that lexical model. -/
theorem installation {V : Meaning φ.install} (h : Justified A V b P)
    (a : CrossTarget.Scheduled.Site b.world) (ha : a ∈ sites b.files) :
    ∃ x : Reconstruction.Whole.Installation φ.install a.install.extension a.scope a.decl a.pub,
      A.install x ∧ ∀ I, permitted P b.files.extension C I →
        let M := (restore b.files.extension I).reduct a.suffix.hom
        letI := M.types
        V x M ∧ ∀ (δ : TyEnv (Schema.width xs)) (ρ : HOLLight.TypeValuation.{0})
          (k : Nat) (r : Ref a.after.frag (Schema.width xs))
          (found : (Schema.binding xs).refs[k]? = some (r.map a.suffix.hom)),
          HOLLight.ConstEval (Schema.project I δ) ρ (.user k []) (ty (Schema.layout xs).types r.type)
            (encode M.types δ ρ ((Schema.binding xs).covers (List.mem_of_getElem? found)) (r.eval M.terms δ)) := by
  obtain ⟨x, ok, law⟩ := h a ha
  exact ⟨x, ok, fun I allowed => ⟨law C ⟨_, (Development.Target.permitted_iff _ _ _ I).mp allowed⟩,
    fun δ ρ _ _ found => (Schema.binding xs).eval_global (restore b.files.extension I).terms δ ρ found⟩⟩

open Reconstruction.Expression (Handler Realizes)
open Reconstruction.Whole (Saved)
open Directives.Inline (instantiate eval_instantiate InstCtx)

universe z

/-- Read an open native term back as the checked source expression. The
substitution includes the padding into a common context and concrete
instances. The two local environments agree across the substitution. -/
theorem denote {v w : Elaboration.World} (f : Elaboration.Extension w v)
    {s : Saved w} {x : s.Tree φ} (h : s.Matches A x) {c : s.site.Code w.frag}
    (issued : c.erase = s.linked) {m} (σ : Fin s.params.length → Ty m)
    {Γ} (ctx : InstCtx σ s.site.ctx Γ) {l : Layout m} {B : Binding v.frag l} {y}
    (e : Represents B 0 (instantiate σ ctx (c.map f.hom)) y) (fit : Fits l.types Γ [])
    {T : TypeModel} {M : Model v.frag} {δ : TyEnv m} {N : HOLLight.Model.{z} l.sig}
    (R : Representation B M δ N) (ρ : HOLLight.TypeValuation.{z}) (ν : HOLLight.FreeEnv N ρ)
    (data : (M.reduct f.hom).reduct w.data = Data.model)
    (lists : (M.reduct f.hom).reduct w.lists = Lists.model)
    (μ : Handler (φ.forms w s.ns s.params) (Reconstruction.Expression.Site.Value (fun i => (σ i).denote δ)))
    (law : Realizes (M.reduct f.hom) (fun i => (σ i).denote δ) (A.code w s.ns s.params) (A.ok w s.ns s.params) μ)
    (ξ : Env (fun i => (σ i).denote δ) s.site.ctx) (locals : ∀ i, HEq (R.pull ρ fit ν .empty i) (ξ i)) :
    HEq ((R.encode ρ (e.covers fit.covers)).symm ((e.checked fit).denote N ρ ν .empty))
      (x.denote (M.reduct f.hom) _ μ ξ) := by
  rw [R.denote, Equiv.symm_apply_apply]
  exact (eval_instantiate M δ σ _ ctx _ ξ locals).trans
    (heq_of_eq (h.linked_eval issued f M _ μ data lists law ξ))

end Silmaril.Logic.Lem.ToHOL.Shared.Whole
