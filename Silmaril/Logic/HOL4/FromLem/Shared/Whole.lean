module

public import Silmaril.Logic.HOL4.FromLem.Shared.Source
public import Silmaril.Logic.Lem.ToHOL.Shared.Whole
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Thms
import Silmaril.Logic.Lem.Standard.VerifiedTargets.Imports
import Silmaril.Proofs.Logic.HOL4.FromLem.Shared.Whole

/-! # Original Lem meanings and consequences in the joint HOL4 room -/

public section
namespace Silmaril.Logic.HOL4.FromLem.Shared.Whole
open Lem
open Lem.Reconstruction.Whole (Profile Alignment ReaderAt Certificate Saved)
open Lem.ToHOL.Shared (Site entries goalSite)
open Lem.ToHOL.Shared.Schema (width)
open Lem.ToHOL.Shared.Whole (Reading job)
open Lem.Development (linked InstallPolicy Contract)
open Lem.Development.Target (permitted)
open Lem.Standard.VerifiedTargets (Imports restore)

variable {t reg w fs} {b : Elaboration.Build t reg w fs}
  {φ : Profile} {A : Alignment φ} {r D} {R : ReaderAt A r D} (u : Certificate R b)
  {O : TypeOps} {B : Library O} {S : Signature O} (L : Scope b B S)
  {P : InstallPolicy} {C : Contract w.frag} (V : Parameters B (width (entries b)))

/-- The common reader's jobs are exactly the ones in the earlier tree-based compiler. -/
theorem goals : (compile L).goals = (Reconstruction.Whole.goals b u.tree u.matches).attach.map
    (fun x => (x.val.claim.job, schema L (goalSite b (job u x)))) :=
  original_goals L u.tree u.matches

/-- Each assignment may use a separately supplied fitting model. -/
theorem project_iff (J : Joint P C L V) (x : Reading u) (μ : x.val.Meaning J.input.types)
    (law : x.val.Realized (J.read.val.reduct x.val.claim.extension.hom) μ) :
    (jointRoom P C L V).Sat J (conclusion L V (job u x)) ↔
      x.val.Holds (J.read.val.reduct x.val.claim.extension.hom) μ :=
  original_iff u.tree u.matches J x μ law

variable (sep : B.Separated) (inj : Function.Injective (fun k => (L k).key))

include sep inj in
/-- A simultaneous witness works for all readings, before choosing which
ones have justified lexical meanings. -/
theorem simultaneous (W : Parameters B (capacity b)) (X : (linked b P C).Model) :
    ∃ N, Fits L X.val N ∧ Represents L X.val N ∧
      ∀ (x : Reading u) (μ : x.val.Meaning X.val.types),
        x.val.Realized (X.val.reduct x.val.claim.extension.hom) μ →
          ((∀ σ, (room S).Sat (.mk N) (sentence L (goalSite b (job u x)) σ)) ↔
            x.val.Holds (X.val.reduct x.val.claim.extension.hom) μ) := by
  obtain ⟨N, fit, all, rows⟩ := Shared.simultaneous L sep inj X W
  exact ⟨N, fit, all, fun x μ law => ((rows _).trans (ToHOL.Shared.goal_iff b X.val (job u x))).trans
    (x.val.holds_iff X.val μ law)⟩

include sep inj in
/-- One admitted source counterexample refutes a designated native
conclusion while validating all equation and premise instances together.
Realization at other inputs is unnecessary. -/
theorem countermodel (X : (linked b P C).Model) (ps : Set (Reading u)) (q : Reading u)
    (μ : (x : Reading u) → x.val.Meaning X.val.types)
    (law : ∀ x ∈ insert q ps, x.val.Realized (X.val.reduct x.val.claim.extension.hom) (μ x))
    (yes : ∀ x ∈ ps, x.val.Holds (X.val.reduct x.val.claim.extension.hom) (μ x))
    (no : ¬q.val.Holds (X.val.reduct q.val.claim.extension.hom) (μ q)) :
    ∃ N, Fits L X.val N ∧
      .mk N ∈ (room S).modelsOf ((presentation L).axioms ∪ instances L (goalSite b '' (job u '' ps))) ∧
      ¬(room S).Sat (.mk N) (conclusion L V (job u q)) :=
  Proofs.countermodel u L V sep inj X ps q μ law yes no

variable (P C)
  (μ : ∀ I : Core.Interpretation (Imports b.files.extension), permitted P b.files.extension C I →
    (x : Reading u) → x.val.Meaning I.types)
  (ps : Set (Reading u)) (q : Reading u)
  (law : ∀ I ok, ∀ x ∈ insert q ps,
    x.val.Realized ((restore b.files.extension I).reduct x.val.claim.extension.hom) (μ I ok x))

include sep inj law in
/-- Only the selected premises and conclusion need realization. Each
premise ranges over all its assignments on the same permitted input. -/
theorem rooms_iff :
    (jointRoom P C L V).Entails (conclusion L V '' (job u '' ps)) (conclusion L V (job u q)) ↔
      ∀ I ok, (∀ x ∈ ps, x.val.Holds ((restore b.files.extension I).reduct x.val.claim.extension.hom) (μ I ok x)) →
        q.val.Holds ((restore b.files.extension I).reduct q.val.claim.extension.hom) (μ I ok q) :=
  (entails_iff P C L V sep inj _ _).symm.trans (ToHOL.Shared.Whole.inputs_iff u P C μ ps q law)

include sep inj law in
/-- Each hypothesis of the sorted derivation must be an instance of
a defining equation or of a premise explicitly selected from the readings. -/
theorem of_proves (H : List (Sentence S))
    (hyps : ∀ p ∈ H, p ∈ (presentation L).axioms ∪ instances L (goalSite b '' (job u '' ps)))
    (proof : HOL.Proves HOL.emptyBound (H.map fun p => p.lower.tm) (conclusion L V (job u q)).lower.tm) :
    ∀ I ok, (∀ x ∈ ps, x.val.Holds ((restore b.files.extension I).reduct x.val.claim.extension.hom) (μ I ok x)) →
      q.val.Holds ((restore b.files.extension I).reduct q.val.claim.extension.hom) (μ I ok q) :=
  (ToHOL.Shared.Whole.inputs_iff u P C μ ps q law).mp (Shared.of_proves P C L V sep inj _ _ H hyps proof)

open Lem.Standard.Denotation.Whole (Justified Meaning)

/-- Choose operands once per installation. Their meaning and the native
instances used by this history agree in every fitting model. -/
theorem installation {U : Meaning φ.install} (ok : Justified A U b P)
    (j : CrossTarget.Scheduled.Site b.world) (hj : j ∈ CrossTarget.Scheduled.sites b.files) :
    ∃ x : Reconstruction.Whole.Installation φ.install j.install.extension j.scope j.decl j.pub,
      A.install x ∧ ∀ (X : (linked b P C).Model),
        let M := X.val.reduct j.suffix.hom
        U x M ∧ ∀ N, Fits L X.val N → ∀ (i : Site b) (v : Core.Ref j.after.frag i.val.1)
          (mem : v.map j.suffix.hom ∈ i.val.2.refs) (σ : Fin i.val.1 → Ty O 0),
          let τ := fun k => (ty B (v.args k)).subst σ
          HEq ((L ⟨_, covers i _ mem⟩).read N τ) (M.terms _ v.sym (params N.families τ)) := by
  obtain ⟨x, h, val⟩ := ok j hj
  exact ⟨x, h, fun X => ⟨val C X, fun N fit i _ mem σ => (aligned L N X fit i _ mem σ).elim fun _ e => e⟩⟩

/-- For an expression drawn from a row, both occurrence checks below
follow just from membership and the model's equations and inputs. -/
theorem uses (X : (linked b P C).Model) (N : Model S) (fit : Fits L X.val N)
    (i : Site b) {d} {Γ : Core.Ctx i.val.1 d} {a} (c : Core.Term b.world.frag Γ a)
    (mem : ToHOL.refs c ⊆ i.val.2.refs) (σ : Fin i.val.1 → Ty O 0) :
    OnUses (covered b) c ∧ OnUses (Hit L X.val N σ) c :=
  ⟨(Mapping.onUses_iff _ _).mpr (fun r h => covers i r (mem h)),
    (Mapping.onUses_iff _ _).mpr (fun r h => aligned L N X fit i r (mem h) σ)⟩

open Reconstruction.Expression (Handler Realizes)
open Directives.Inline (instantiate InstCtx eval_instantiate)

/-- Interpret an issued open expression after source substitution and
native grounding. No unrelated expressions or globals need to agree. -/
theorem denote {v} (f : Elaboration.Extension v b.world)
    {s : Saved v} {x : s.Tree φ} (h : s.Matches A x)
    {c : s.site.Code v.frag} (issued : c.erase = s.linked)
    {m} (θ : Fin s.params.length → Core.Ty m) {Γ} (ctx : InstCtx θ s.site.ctx Γ)
    (σ : Fin m → Ty O 0) {T : Core.TypeModel} (M : Core.Model b.world.frag)
    (N : Model S) (std : Standard B N.families)
    (seen : OnUses (covered b) (instantiate θ ctx (c.map f.hom)))
    (hit : OnUses (Hit L ⟨T, M⟩ N σ) (instantiate θ ctx (c.map f.hom)))
    {Δ} (z : Slots B Γ Δ) (ρ : Core.Env (params N.families σ) Γ)
    (η : Env N.families (Δ.map (Fam.subst σ)))
    (vars : ∀ i, HEq ((Term.var ((z i).subst σ)).denote N η) (ρ i))
    (data : (M.reduct f.hom).reduct v.data = Core.Data.model)
    (lists : (M.reduct f.hom).reduct v.lists = Core.Lists.model)
    (μ : Handler (φ.forms v s.ns s.params)
      (Reconstruction.Expression.Site.Value (fun i => (θ i).denote (params N.families σ))))
    (realizes : Realizes (M.reduct f.hom) (fun i => (θ i).denote (params N.families σ))
      (A.code v s.ns s.params) (A.ok v s.ns s.params) μ)
    (ξ : Core.Env (fun i => (θ i).denote (params N.families σ)) s.site.ctx) (locals : ∀ i, HEq (ρ i) (ξ i)) :
    HEq (((emit L (instantiate θ ctx (c.map f.hom)) seen z).subst σ).denote N η)
      (x.denote (M.reduct f.hom) _ μ ξ) :=
  (eval_emit L ⟨T, M⟩ N std σ _ seen hit z ρ η vars).trans
    ((eval_instantiate M _ θ _ ctx ρ ξ locals).trans (heq_of_eq (h.linked_eval issued f M _ μ data lists realizes ξ)))

open Reconstruction.Expression.Read

/-- The same public definition at every occurrence and native substitution,
in any model fitting the designated Standard interpretation. -/
theorem definition {ss k sig} {d : Lem.Standard.Linked t ss}
    (L : Scope d.development B S) (u : Combined.Certificate d k sig) (N : Model S)
    (fit : Fits L (Development.runtime d.development.world) N)
    (i : Site d.development) (args : Fin sig.params.length → Core.Ty i.val.1)
    (mem : Core.Ref.mk sig.scheme u.value.symbol args ∈ i.val.2.refs) (σ : Fin i.val.1 → Ty O 0) :
    let τ := fun j => (ty B (args j)).subst σ
    HEq ((L ⟨_, covers i _ mem⟩).read N τ)
      (Combined.denote u (fun j => @Core.Ty.denote _ d.prepared.types (params N.families σ) (args j))) := by
  have std := (congrArg (fun T => @Standard _ T B N.families) d.development.files.extension.types_eq).mp fit.standard
  erw [← funext (fun j => pointed_ty std σ (args j))]
  exact (aligned L N (Development.adaptedModel d.development) fit i _ mem σ).elim fun _ h =>
    (h.trans (Lem.Standard.VerifiedTargets.import_value u.value _)).trans (heq_of_eq (Combined.denotes u _))

end Silmaril.Logic.HOL4.FromLem.Shared.Whole
