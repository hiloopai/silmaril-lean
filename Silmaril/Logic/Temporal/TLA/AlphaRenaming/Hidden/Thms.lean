module

public import Silmaril.Logic.Temporal.TLA.AlphaRenaming.Hidden.Defs
import Silmaril.Proofs.Logic.Temporal.TLA.AlphaRenaming.Hidden

/-! # A hidden binder through INSTANCE: denotation, reindexing and renaming

Over the fragment of `Defs`:

* `Fml.lower_toFormulaIn` (pass to reference): when every hidden coordinate is
  apart from the flexible coordinates of the other spellings in scope
  (`Fml.Admissible`), the lowered formula is, as a Core `Formula`, the
  reference formula `Fml.denote` at the valuation of spellings that the
  environment induces. This holds for every interpretation, rigid assignment,
  witness assignment and state space, so for `\EE` and `\AA` it is the
  stutter-equivalent hiding of the Core.
* `Fml.lower_reindex` (private target coordinate): two admissible choices of
  hidden coordinates give the same Core formula.
* `Fml.lower_renameBinder` (source spelling): respelling a hidden binder and
  its free uses to a spelling that does not occur in the body gives the same
  lowered form, with the binder at the same declaration identity.
* `Fml.admissible_declared` (declaration identity): the resolver's choice,
  the declaration site, is admissible when every flexible reference into the
  home module is to a shallower site, in particular when the WITH
  replacements are host declarations.
* `Fml.denote_map` and `Fml.lower_instance` (instantiation): a replay whose
  references are the home ones read through a state map `g` is the home
  formula on the image behavior. The hidden case uses the Core law
  `hide_map_iff`.

That the compiled passes produce `Spec.toSurface` and `Fml.lower` is checked on
fixtures in `Examples`. -/

public section

namespace Silmaril.Logic.Temporal.TLA.AlphaRenaming.Hidden

open Resolution DataElab DataElab.Temporal
open Surface (Ident Quantifier)

universe u

variable {V : Type u} {signature : ExternalSignature}

/-- **Pass to reference.** An admissible lowering denotes the reference formula. -/
theorem Fml.lower_toFormulaIn (I : Interpretation V signature) (ρ : RigidEnv V) (w : Witnesses V)
    (coord : Site → BindingId) (F : Fml) (env : Env) (site : Site) (adm : F.Admissible env coord site)
    {S : Type u} (read : S → State V) :
    (F.lower env coord site).toFormulaIn I ρ w read = F.denote I.booleans (env.valuation ρ read) :=
  Proofs.Logic.Temporal.TLA.AlphaRenaming.Hidden.fml_lower_toFormulaIn I ρ w coord F env site adm read

/-- **Reindexing.** Any two admissible coordinate choices give the same Core formula. -/
theorem Fml.lower_reindex (I : Interpretation V signature) (ρ : RigidEnv V) (w : Witnesses V)
    {coord₁ coord₂ : Site → BindingId} (F : Fml) (env : Env) (site : Site)
    (adm₁ : F.Admissible env coord₁ site) (adm₂ : F.Admissible env coord₂ site) {S : Type u}
    (read : S → State V) :
    (F.lower env coord₁ site).toFormulaIn I ρ w read = (F.lower env coord₂ site).toFormulaIn I ρ w read := by
  rw [F.lower_toFormulaIn I ρ w coord₁ env site adm₁, F.lower_toFormulaIn I ρ w coord₂ env site adm₂]

/-- **Source spelling.** A fresh respelling of a hidden binder lowers to the same form. -/
theorem Fml.lower_renameBinder (coord : Site → BindingId) (env : Env) (site : Site) (kind : Quantifier)
    {old new : Ident} (body : Fml) (fresh : new ∉ body.names) :
    (Fml.hidden kind new (body.rename old new)).lower (signature := signature) env coord site =
      (Fml.hidden kind old body).lower env coord site :=
  Proofs.Logic.Temporal.TLA.AlphaRenaming.Hidden.fml_lower_renameBinder coord env site kind body fresh

/-- **Declaration identity.** Declaration-site coordinates are admissible when every
flexible reference into the home module is to a site no deeper than `site`. -/
theorem Fml.admissible_declared (F : Fml) (env : Env) (site : Site)
    (below : ∀ spelling path, env spelling = .flexible (.declared ⟨site.moduleId, path⟩) →
      path.length ≤ site.path.length) :
    F.Admissible env .declared site :=
  Proofs.Logic.Temporal.TLA.AlphaRenaming.Hidden.admissible_declared F env site below

/-- The reference formula commutes with a state map, by `hide_map_iff` at each hidden binder. -/
theorem Fml.denote_map (B : Booleans V) (F : Fml) {S T : Type u} (val : S → Ident → V) (g : T → S)
    (σ : Behavior T) (n : Nat) :
    (F.denote B fun t => val (g t)).Holds σ n ↔ (F.denote B val).Holds (σ.map g) n :=
  Proofs.Logic.Temporal.TLA.AlphaRenaming.Hidden.denote_map B F val g σ n

/-- **Instantiation.** If each host reference reads, at `s`, what the home reference
reads at `g s`, the replayed formula holds on `σ` iff the home formula holds on `σ.map g`. -/
theorem Fml.lower_instance (I : Interpretation V signature) (ρ : RigidEnv V) (coord : Site → BindingId)
    (F : Fml) (site : Site) (host home : Env) (g : State V → State V)
    (hostAdm : F.Admissible host coord site) (homeAdm : F.Admissible home coord site)
    (agree : ∀ spelling s, (host spelling).read ρ s = (home spelling).read ρ (g s))
    (σ : Behavior (State V)) :
    ((F.lower host coord site).toFormula I ρ).Sat σ ↔ ((F.lower home coord site).toFormula I ρ).Sat (σ.map g) :=
  Proofs.Logic.Temporal.TLA.AlphaRenaming.Hidden.lower_instance I ρ coord F site host home g hostAdm homeAdm
    agree σ

end Silmaril.Logic.Temporal.TLA.AlphaRenaming.Hidden
