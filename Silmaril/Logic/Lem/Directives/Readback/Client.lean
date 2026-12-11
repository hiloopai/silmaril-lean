module

public import Silmaril.Logic.Lem.Directives.Readback.Thms
public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Defs

/-! # Paired ground programs built from checked source replacements -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Readback
open Core Datatype.Indexed.Ground.Client
variable {t reg w fs} {b : Elaboration.Build t reg w fs} {q : Names} {D E : TypeModel}

variable {A B : Ty 0}

/-- Even a uniquely decoded tag needs a carrier interpretation. Two
nominal source types can share one native type. -/
abbrev TypeUse.Coordinates {fields} (_ : TypeUse q b A B fields) (D E : TypeModel) :=
  Value D A ≃ Value E B

section Transport

variable {F : Fragment} {I : Standard.VerifiedTargets.Emitted.ImportsTable F}
  {k d : Nat} {Γ : Ctx 0 d} {as : Fin k → Ty 0} {bs : Fin k → Ty 0} {z : Term F Fin.elim0 (Ty.arrows bs B)}
  (a : TermUse q I b (Ty.arrows as A) z)
  (L : @Model D b.world.frag) (R : @Model E F)
  (ins : ∀ i, Value D (as i) ≃ Value E (bs i))
  (res : Value D A ≃ Value E B)

/-- One call, with independent native carriers. A prefix may return a
function whose coordinate conversion acts on the remaining arguments. -/
def TermUse.RelatedAt (xs : ∀ i, Value D (as i)) :=
  res (@Curried.uncurry _ D Fin.elim0 _ as A (@Term.value _ D _ _ L a.source Fin.elim0) xs) =
    @Curried.uncurry _ E Fin.elim0 _ bs B (@Term.value _ E _ _ R z Fin.elim0) (fun i => ins i (xs i))

/-- The caller environments, binder counts and terms can all differ.
The output relation composes by supplying the input relations of another call. -/
theorem TermUse.transport_iff {e} {Δ : Ctx 0 e}
    (xs : ∀ i, Term b.world.frag Γ (as i)) (ys : ∀ i, Term F Δ (bs i))
    (ρ : @Env _ _ D Fin.elim0 Γ) (σ : @Env _ _ E Fin.elim0 Δ)
    (args : ∀ i, ins i (run L (xs i) ρ) = run R (ys i) σ) :
    res (run L (applyUnder a.source xs) ρ) = run R (applyUnder z ys) σ ↔
      a.RelatedAt L R ins res (fun i => run L (xs i) ρ) := by
  unfold run at *; rw [eval_applyUnder, eval_applyUnder, ← funext args]; rfl

end Transport

/-- The ground client's coordinates point from target back to source. -/
def TypeUse.pair {fields} (u : TypeUse q b A B fields) (e : u.Coordinates D E) : Types D E :=
  ⟨A, B, e.symm⟩

variable {F : Fragment} {I : Standard.VerifiedTargets.Emitted.ImportsTable F}
  {L : @Model D b.world.frag} {R : @Model E F} {k d} {Γ : Context D E d}
  (ins : Fin k → Types D E) (res : Types D E)
  {rhs : Term F Fin.elim0 (Ty.arrows (fun i => (ins i).dst) res.dst)}
  (u : TermUse q I b (Ty.arrows (fun i => (ins i).src) res.src) rhs)

/-- The operation need only agree on tuples reachable from these
arguments. Both outputs can be rechecked, composed and abstracted with
the ordinary ground client API. -/
def TermUse.program (xs : ∀ i, Program L R Γ (ins i))
    (ok : ∀ ρ, u.RelatedAt L R (fun i => (ins i).back.symm) res.back.symm
      (fun i => run L (xs i).src (Γ.env ρ))) : Program L R Γ res where
  src := applyUnder u.source fun i => (xs i).src
  dst := applyUnder rhs fun i => (xs i).dst
  commutes ρ := by
    have args := fun i => (ins i).back.symm_apply_eq.mpr ((xs i).commutes ρ).symm
    have e := (u.transport_iff L R _ _ _ _ (Γ.env ρ) ρ args).mpr (ok ρ)
    exact (res.back.symm_apply_eq.mp e).symm

end Silmaril.Logic.Lem.Directives.Readback
