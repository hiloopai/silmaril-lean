module

public import Silmaril.Logic.HOL4.FromLem.Shared.Ports
import Silmaril.Proofs.Logic.HOL4.FromLem.Shared.Translation

/-! # Exact instance semantics of every joint HOL4 row -/

public section
namespace Silmaril.Logic.HOL4.FromLem.Shared
open Lem
open Lem.ToHOL.Shared (Row Site Goal collect laws goalSite)

variable {O : TypeOps} {B : Library O} {S : Signature O}
variable {t reg w fs} {b : Elaboration.Build t reg w fs} (L : Scope b B S)
  (M : Core.Interpretation b.world.frag) (N : Model S)

theorem equation_labels :
    (compile L).equations.map Prod.fst = (Development.Target.hol.equations b.files.extension).map Prod.fst := by
  rw [← ToHOL.Shared.equations_eq b]
  erw [compile, List.map_map, List.map_map]
  exact List.attach_map_val (f := Prod.fst)

theorem goal_labels : (compile L).goals.map Prod.fst = b.files.jobs.filter Elaboration.Job.isClaim := by
  rw [← Development.Target.goals_jobs (c := Lem.ToHOL.lower), ← ToHOL.Shared.goals_eq b]
  erw [compile, List.map_map, List.map_map]
  exact List.attach_map_val (f := Prod.fst)

/-- The native assumption set consists exactly of instances of the
compiled equation list. -/
theorem axioms_iff (p : Sentence S) :
    p ∈ (presentation L).axioms ↔ ∃ x ∈ (compile L).equations, ∃ σ, x.2.2.subst σ = p :=
  Proofs.axioms L p

/-- Keeps positions even when labels or bodies repeat. -/
theorem goals_eq : (compile L).goals =
    b.obligations.attach.map (fun q => (q.val.job, schema L (goalSite b q))) :=
  Proofs.goals L

variable {n d : Nat} {Γ : Core.Ctx n d} {a : Core.Ty n}

/-- The traversal retains every scheme and actual argument in source order. -/
theorem emit_occurrences {Δ} (x : Core.Term b.world.frag Γ a) (h : OnUses (covered b) x) (v : Slots B Γ Δ) :
    occurrences (emit L x h v) = (ToHOL.refs x).pmap (resolved L) ((Mapping.onUses_iff _ _).mp h) :=
  Proofs.emit_occurrences L x h v

theorem occurrences_subst {Δ : List (Ty O n)} {A m} (x : Term S Δ A) (σ : Fin n → Ty O m) :
    occurrences (x.subst σ) = (occurrences x).map (Instance.subst σ) :=
  Proofs.occurrences_subst x σ

/-- Universal closure and additional witness arguments introduce no
new declared constants. Repeated and anonymous uses are retained. -/
theorem schema_occurrences (i : ToHOL.Shared.Site b) :
    occurrences (schema L i).2 = i.val.2.refs.pmap (resolved L) (covers i) :=
  Proofs.template_occurrences L i.val.2 (covers i)

theorem sentence_occurrences (i : ToHOL.Shared.Site b) (σ : Fin i.val.1 → Ty O 0) :
    occurrences (sentence L i σ) = (i.val.2.refs.pmap (resolved L) (covers i)).map (Instance.subst σ) :=
  (occurrences_subst (schema L i).2 σ).trans (congrArg _ (schema_occurrences L i))

/-- A constructed model can also interpret new clients using these
declarations, without adding the clients to the equation list. -/
theorem Represents.uses (all : Represents L M N) (σ : Fin n → Ty O 0)
    (x : Core.Term b.world.frag Γ a) (h : OnUses (covered b) x) : OnUses (Hit L M N σ) x :=
  OnUses.mono (fun r hr => ⟨hr, all ⟨declaration r, hr⟩ _⟩) x h

variable (std : @Standard _ M.types B N.families)
include std

/-- Evaluation of an open term needs only its own occurrences at this
substitution and corresponding values in the two environments. -/
theorem eval_emit {Δ} (σ : Fin n → Ty O 0) (x : Core.Term b.world.frag Γ a)
    (h : OnUses (covered b) x) (ok : OnUses (Hit L M N σ) x) (v : Slots B Γ Δ)
    (ρ : @Core.Env _ _ M.types (params N.families σ) Γ)
    (η : Env N.families (Δ.map (Fam.subst σ)))
    (vars : ∀ i, HEq ((Term.var ((v i).subst σ)).denote N η) (ρ i)) :
    letI := M.types
    HEq (((emit L x h v).subst σ).denote N η) (x.eval M.terms (params N.families σ) ρ) :=
  Proofs.eval L M N σ std x h ok v ρ η vars

/-- Both sides quantify over every local environment. Only the leaves
of this row at this substitution need to agree. -/
theorem sat_iff (i : Site b) (σ : Fin i.val.1 → Ty O 0)
    (ok : ∀ r ∈ i.val.2.refs, Hit L M N σ r) :
    (room S).Sat (.mk N) (sentence L i σ) ↔ i.val.2.At M (params N.families σ) :=
  Proofs.template_iff L M N σ std _ _ ok

theorem preserves (ok : Aligned L M N) (i : Site b)
    (h : Lem.ToHOL.family.holds M i.val.2.source) (σ : Fin i.val.1 → Ty O 0) :
    (room S).Sat (.mk N) (sentence L i σ) :=
  (sat_iff L M N std i σ (fun r hr => ok i r hr σ)).mpr ((i.val.2.holds_iff M).mp h _)

theorem models (ok : Aligned L M N) (hs : Development.Target.hol.Solves b.files.extension M) :
    CategoryTheory.Discrete.mk N ∈ (room S).modelsOf (presentation L).axioms := by
  rintro _ ⟨i, hi, σ, rfl⟩
  exact preserves L M N std ok i ((ToHOL.Shared.solves_iff b M).mpr hs i hi) σ

end Silmaril.Logic.HOL4.FromLem.Shared
