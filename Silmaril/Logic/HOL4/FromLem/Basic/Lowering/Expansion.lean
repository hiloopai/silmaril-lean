module

public import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Thms
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.History
public import Silmaril.Logic.Lem.Directives.Linker.Agreement

@[expose] public section

/-! # Checking a native comparator against an already expanded Lem call -/

namespace Silmaril.Logic.HOL4.FromLem.Basic.Lowering

open Lem
open Lem.Directives.Linker (beta sameSyntaxWith eval_beta)
open Lem.Standard.VerifiedTargets (Selection unfoldTerm unfold_eval)

variable {O : TypeOps} {p : Mapping.Plan} {L : Library O} {S : Signature O}
  {n d : Nat} {Γ : Core.Ctx n d} {a : Core.Ty n} {reg start fs} (b : Elaboration.Build .hol reg start fs)

/-- Replay the defining equation of structural equality only. A generated
wrapper stays named even when its body would compute the same value. -/
def keepNamed : Selection := (· != Lem.Library.Basic.Op.structural.key)

/-- Evidence about typed syntax. The model and import obligations can be
supplied after checking. -/
def ExpandsTo (candidate actual : Core.Term b.world.frag Γ a) : Prop :=
  beta (unfoldTerm b.files.extension keepNamed candidate) = beta actual

/-- Partial comparison of identities, schemes and every type argument
under binders. A failed comparison says nothing about semantic equality. -/
def expands? (candidate actual : Core.Term b.world.frag Γ a) :
    Option (PLift (ExpandsTo b candidate actual)) := do
  let ⟨eq⟩ ← sameSyntaxWith b.world.symbolEq
    (beta (unfoldTerm b.files.extension keepNamed candidate)).erase (beta actual).erase
  return ⟨Core.Term.erase_injective eq⟩

def checkExpanded (p : Mapping.Plan) (L : Library O) (S : Signature O)
    (candidate actual : Core.Term b.world.frag Γ a) :
    Option {_u : Annotated p L S candidate // ExpandsTo b candidate actual} := do
  let u ← check p L S (b.files.extension.trackKeys fun _ _ => none) candidate
  let ⟨eq⟩ ← expands? b candidate actual
  return ⟨u, eq⟩

variable {b} {candidate actual : Core.Term b.world.frag Γ a}

/-- Even outside the designated runtime, the comparison respects every
interpretation that satisfies the checked definition history. -/
theorem ExpandsTo.eval {T : Core.TypeModel} {M : @Core.Model T b.world.frag}
    {P : Development.InstallPolicy} {C : Development.Contract start.frag}
    (eq : ExpandsTo b candidate actual)
    (adm : Core.Interpretation.mk T M ∈ (Development.follow P b.files.extension C).admitted)
    (δ : Core.TyEnv n) (ρ : Core.Env δ Γ) : candidate.eval M δ ρ = actual.eval M δ ρ :=
  (unfold_eval b.files.extension adm keepNamed candidate δ ρ).symm.trans
    ((eval_beta M δ ρ _).symm.trans (eq ▸ eval_beta M δ ρ actual))

theorem ExpandsTo.same (eq : ExpandsTo b candidate actual) :
    Directives.Linker.Same b.world.frame candidate actual :=
  eq.eval ((Development.runtime_admitted b.files.extension ⟨Set.univ, ∅⟩).2 ⟨Set.mem_univ _, fun _ h => h.elim⟩)

/-- Open, polymorphic terms need contracts only for the native uses. -/
theorem ExpandsTo.kernel (eq : ExpandsTo b candidate actual) (u : Annotated p L S candidate)
    (K : KernelModel O) (std : @Standard O b.world.types L K.families)
    (σ : Fin n → Ty O 0) (ok : OnUses (Required (K.restrict S) σ) u.val)
    {Δ : List (Ty O n)} (v : Slots L Γ Δ) (ρ : @Core.Env _ _ b.world.types (params K.families σ) Γ)
    (ν : @HOL.FreeEnv _ K.families.toHOL) (η : Env K.families (Δ.map (Fam.subst σ)))
    (vars : ∀ i, HEq ((Term.var ((v i).subst σ)).denote (K.restrict S) η) (ρ i)) :
    letI := K.families.toHOL
    letI := K.terms
    letI := b.world.types
    HEq (((translateWith globals u.val v).subst σ).lower.typing.value ν η)
      (actual.eval b.world.runtime (params K.families σ) ρ) :=
  (heq_of_eq (((translateWith globals u.val v).subst σ).value_lower K ν η)).trans
    ((Lowering.eval (N := K.restrict S) std σ u ok v ρ η vars).trans (heq_of_eq (eq.same _ ρ)))

/-- The native term denotes the actual claim, even if its Core spelling
no longer mentions the comparator. -/
theorem ExpandsTo.claim_run {t : Elaboration.ClosedBool b.world.frag} {c : Elaboration.Claim b.world}
    (eq : ExpandsTo b t c.term) (u : Annotated p L S t) {N : Model S}
    (std : @Standard O b.world.types L N.families) (ok : OnUses (Required N Fin.elim0) u.val) :
    (closed u).closed N = c.run :=
  (closed_bool std u ok).trans (eq.same _ _)

theorem ExpandsTo.claim_iff {t : Elaboration.ClosedBool b.world.frag} {c : Elaboration.Claim b.world}
    (eq : ExpandsTo b t c.term) (u : Annotated p L S t) (K : KernelModel O)
    (std : @Standard O b.world.types L K.families) (ok : OnUses (Required (K.restrict S) Fin.elim0) u.val)
    (V : Family.Supply) :
    (kernelRoom O).Sat (.mk K) (closed u).lower ↔ Family.family.holds ⟨_, b.world.runtime⟩ (Family.claim V c) :=
  (sat_lower K (closed u)).trans ((iff_of_eq (congrArg (· = true)
    (eq.claim_run (N := K.restrict S) u std ok))).trans (Family.claim_run_iff V c).symm)

end Silmaril.Logic.HOL4.FromLem.Basic.Lowering
