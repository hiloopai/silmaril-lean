module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Imports
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.HOL4
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Isabelle

/-! # Native observations of linked Lem definitions

See [the guide](../../../../../docs/projects/logic/lem-verified-targets.md)
for the difference between checking a retained instance and validating a printer.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets

open Core
open Elaboration (Key DevelopmentWith)
open HOL4.FromLem.Mapping (Annotated Compatible)

variable {t : Surface.Target} {p : Prepared t} {fs : List Surface.File} {key : Key}
  {n d : Nat} {Γ : Ctx n d} {a : Ty n}

/-- Use the build returned by `linkFiles` or `Linked.development`.
Retain resolvable foreign term keys, leaving the artifact list intact. -/
def selectedTerm (b : DevelopmentWith p.rules p.types fs) (x : Term b.world.frag Γ a) :=
  unfoldTerm b.files.extension (retainSites (b.files.jobs.filter foreignSite)) x

theorem selected_eval (b : DevelopmentWith p.rules p.types fs) (x : Term b.world.frag Γ a)
    (δ : TyEnv n) (ρ : @Env _ _ b.world.types δ Γ) :
    letI := b.world.types
    (selectedTerm b x).eval b.world.runtime δ ρ = x.eval b.world.runtime δ ρ :=
  unfold_eval b.files.extension (Development.adaptedModel b).property _ x δ ρ

theorem selected_holds_iff (b : DevelopmentWith p.rules p.types fs) (x : Term b.world.frag Γ .bool) :
    (selectedTerm b x).close.holds (Development.runtime b.world) ↔ x.close.holds (Development.runtime b.world) :=
  forall_congr' fun δ => forall_congr' fun ρ => iff_of_eq (congrArg (· = true) (selected_eval b x δ ρ))

universe w

/-- A named observation of the *Isabelle selection*, with no implicit
assumption that an installed external printer implements a primitive. -/
theorem isabelle_named {p : Prepared .isabelle} {b : DevelopmentWith p.rules p.types fs}
    (q : Shallow.NamedClaim b key) :
    let x := selectedTerm b q.claim.term
    ∀ (N : ((Isabelle.rooms.{w} Isabelle.HOL.axioms).obj (ToIsabelle.frame x).sig).Mod),
      Lem.ToHOL.Representation (ToIsabelle.frame x).binding b.world.runtime Fin.elim0 N.obj.as.object →
      (Isabelle.Pure.Valid N.obj.as (ToIsabelle.fits x).sentence ↔ q.Holds) :=
  fun N R => (isabelle_iff _ _ (Development.adaptedModel b).property q.claim.term N R).trans
    ⟨fun h => h (fun i => i.elim0), fun h xs => by
      have same : xs = (fun i => i.elim0) := funext fun i => i.elim0
      rw [same]; exact h⟩

/-- Read the actual closed value, including a negative result. An
annotation must forget to the selected term, with the same instances. -/
theorem hol4_named {p : Prepared .hol} {b : DevelopmentWith p.rules p.types fs}
    {O : HOL4.TypeOps} {B : HOL4.FromLem.Library O} {S : HOL4.Signature O}
    {plan : HOL4.FromLem.Mapping.Plan} (q : Shallow.NamedClaim b key)
    (x : Annotated plan B S (selectedTerm b q.claim.term)) (N : HOL4.Model S)
    (std : @HOL4.FromLem.Standard O b.world.types B N.families)
    (ok : Compatible b.world.runtime N Fin.elim0 x) :
    ((HOL4.FromLem.closed (HOL4.FromLem.Mapping.link plan b.world B S) x.val).subst Fin.elim0).closed N =
      q.claim.run := by
  have h := hol4_value _ _ (Development.adaptedModel b).property std Fin.elim0 q.claim.term x ok
  have args : HOL4.FromLem.params N.families Fin.elim0 = Fin.elim0 := funext fun i => i.elim0
  rw [args] at h; exact eq_of_heq h

end Silmaril.Logic.Lem.Standard.VerifiedTargets
