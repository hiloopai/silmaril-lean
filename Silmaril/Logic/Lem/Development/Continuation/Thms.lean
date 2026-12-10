module

public import Silmaril.Logic.Lem.Development.Continuation.Defs
import Silmaril.Proofs.Logic.Lem.Development.Continuation

/-! # Model expansion and actual name lookup after incremental linking -/

@[expose] public section

namespace Silmaril.Logic.Lem.Development
open Core
open Elaboration (World Build Files Key DevelopmentWith)

variable {t : Surface.Target} {fs gs : List Surface.File} {reg : Elaboration.Registry}
  {u : World} (P : InstallPolicy) (C : Contract u.frag) (a : Build t reg u fs)
  (b : Build t a.exports a.world gs)

theorem jobs_append {mid out : Elaboration.Registry} {v w : World}
    (a : Files t reg u fs mid v) (b : Files t mid v gs out w) :
    (a.append b).jobs = a.jobs ++ b.jobs := by
  induction a with
  | nil => rfl
  | cons x more ih => simp only [Files.append, Files.jobs, ih, List.append_assoc]

/-- Keep the public family specification in the namespace of the first
matching job. Use `Build.familySpec_origin` to recover the source site. -/
theorem familySpec_append (k : Key) :
    (a.append b).familySpec k = (a.familySpec k).or (b.familySpec k) := by
  simp only [Build.familySpec, Build.append, jobs_append, List.findSome?_append]

/-- The first match wins, with old terms renamed along the new file chain. -/
theorem named_append (k : Key) :
    named (a.append b) k = ((named a k).map (Sentence.map b.files.extension.hom)).or (named b k) :=
  Proofs.named_append a b k

/-- Public spellings can differ. Equality of the canonical keys suffices
for equality of the native values at every scheme instance. -/
theorem append_value_eq {s : Scheme} {x y : Key} (old : Shallow.Value a x s)
    (now : Shallow.Value (a.append b) y s) (eq : old.key = now.key) (δ : TyEnv s.arity) :
    old.apply δ = now.apply δ :=
  Proofs.append_value_eq a b old now eq δ

theorem append_hom : (appendEmbedding P C a b).hom = b.files.extension.hom :=
  inclusion_hom P b.files.extension _

theorem append_surjective (h : Covers P b.files.extension (linked a P C).contract) :
    Function.Surjective (appendEmbedding P C a b).reduct :=
  (surjective P b.files.extension _ h).comp
    (Set.equivOfEq (congrArg Contract.admitted (append_contract P C a b))).surjective

theorem append_bijective (h : Function.Bijective (inclusion P b.files.extension (linked a P C).contract).reduct) :
    Function.Bijective (appendEmbedding P C a b).reduct :=
  h.comp (Set.equivOfEq (congrArg Contract.admitted (append_contract P C a b))).bijective

variable {r : Elaboration.Rules} {I : TypeModel}

theorem linkAfter_append {hooks : Elaboration.Hooks (some r) I}
    {d : DevelopmentWith r I fs} {next : DevelopmentWith r I (fs ++ gs)}
    (ok : Elaboration.linkAfter hooks d gs = .ok next) :
    ∃ more : Build r.target d.exports d.world gs, next = d.append more :=
  Proofs.linkAfter_append ok

theorem append_continues (d : DevelopmentWith r I fs) (more : Build r.target d.exports d.world gs) :
    Continues d (d.append more) := by
  refine ⟨appendEmbedding pinned _ d more, append_bijective pinned _ d more
    (pinned_bijective _ _ (adapted_models d)), fun k p h => ?_⟩
  rw [append_hom, named_append, h]; rfl

/-- The premise is success of the actual linker under the given hooks. -/
theorem linkAfter_continues {hooks : Elaboration.Hooks (some r) I}
    {d : DevelopmentWith r I fs} {next : DevelopmentWith r I (fs ++ gs)}
    (ok : Elaboration.linkAfter hooks d gs = .ok next) : Continues d next := by
  obtain ⟨more, rfl⟩ := linkAfter_append ok
  exact append_continues d more

variable {s q : Elaboration.Rules} {J K : TypeModel} {hs : List Surface.File}
  {d : DevelopmentWith r I fs} {next : DevelopmentWith s J gs} {last : DevelopmentWith q K hs}

theorem Continues.trans (first : Continues d next) (second : Continues next last) : Continues d last := by
  obtain ⟨f, hf, af⟩ := first
  obtain ⟨g, hg, ag⟩ := second
  exact ⟨f.comp g, hf.comp hg, fun k p h =>
    (ag k _ (af k p h)).trans (congrArg some (Core.plain.map_comp f.hom g.hom p).symm)⟩

/-- Both proofs and refutations of an old native goal survive. -/
theorem Continues.native_iff (h : Continues d next) {k : Key}
    (old : Shallow.NamedClaim d k) (now : Shallow.NamedClaim next k) : old.Holds ↔ now.Holds :=
  Proofs.native_after h old now

/-- The old key is still available for native projection. -/
theorem Continues.claim (h : Continues d next) {k : Key} (old : Shallow.NamedClaim d k) :
    ∃ now : Shallow.NamedClaim next k, old.Holds ↔ now.Holds := by
  obtain ⟨f, bij, keys⟩ := h
  obtain ⟨c, found, _⟩ := Option.map_eq_some_iff.mp (keys k _ (Development.native_iff old).1)
  exact ⟨⟨c, found⟩, Continues.native_iff ⟨f, bij, keys⟩ old _⟩

end Silmaril.Logic.Lem.Development
