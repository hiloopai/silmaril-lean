module

public import Silmaril.Logic.HOL4.FromLem.Assertion.Defs
import Silmaril.Proofs.Logic.HOL4.FromLem.Assertion
import Silmaril.Proofs.Logic.HOL4.FromLem.Names

@[expose] public section

/-! # Borrowing HOL4 consequence for Lem assertions -/

namespace Silmaril.Logic.HOL4.FromLem

open Lem

variable {O : TypeOps} {S : Signature O} {B : Library O} {F : Core.Fragment}
variable {types : Core.TypeModel}
variable {G : Families O} {n : Nat} {L : Link B F S} {M : Core.Model F} {N : Model S}

/-- Transport universal closure through a correspondence of local environments. -/
theorem closeGround_iff {d : Nat} {δ : Core.TyEnv n} (σ : Fin n → Ty O 0)
    (val : ∀ a, Value N.families ((ty B a).subst σ) = Core.Val δ a)
    (Γ : Core.Ctx n d) (body : ∀ Δ, Slots B Γ Δ → Term S (Δ.map (Fam.subst σ)) .bool)
    (p : Core.Env δ Γ → Prop)
    (agree : ∀ Δ v ρ η, (∀ i, HEq ((Term.var ((v i).subst σ)).denote N η) (ρ i)) →
      ((body Δ v).denote N η = true ↔ p ρ)) :
    (closeGround σ Γ body).closed N = true ↔ ∀ ρ, p ρ :=
  Proofs.Logic.HOL4.FromLem.closeGround_iff σ val Γ body p agree

theorem assertion_uses (std : Standard B N.families)
    (p : Core.Sentence F) (σ : Fin p.params → Ty O 0) (ok : OnUses (AgreesAt L M N σ) p.body) :
    (room S).Sat (.mk N) (assertion L p σ) ↔
      ∀ ρ, p.body.eval M (params N.families σ) ρ = true :=
  Proofs.Logic.HOL4.FromLem.assertion_uses std p σ ok

/-- Exact satisfaction at one type assignment, for all local environments. -/
theorem assertion_iff (std : Standard B N.families) (globals : Agrees L M N)
    (p : Core.Sentence F) (σ : Fin p.params → Ty O 0) :
    (room S).Sat (.mk N) (assertion L p σ) ↔
      ∀ ρ, p.body.eval M (params N.families σ) ρ = true :=
  assertion_uses std p σ (globals.uses σ p.body)

/-- Leave every theory outside the builtins and two auxiliary namespaces
available for explicit nominal type representations. -/
theorem exists_library_fresh (n : Nat) :
    ∃ (O : TypeOps) (B : Library O), B.Separated ∧ Nonempty (Parameters B n) ∧
      ∀ q, q.thy ∉ ["LemTypes", "LemParameters", "num", "list", "pair"] → O q = none :=
  Proofs.Logic.HOL4.FromLem.exists_library_fresh n

/-- Mathematical supply of fresh names for a model argument. This does
not compute names for export to an SML script. -/
theorem exists_library (n : Nat) :
    ∃ (O : TypeOps) (B : Library O), B.Separated ∧ Nonempty (Parameters B n) := by
  obtain ⟨O, B, sep, ps, _⟩ := exists_library_fresh n
  exact ⟨O, B, sep, ps⟩

/-- For separated libraries over one operator signature, the only
obstruction is a shared nominal head with different pointed interpretations.
The comparison includes every argument of a higher-kinded operator. -/
theorem joint_standard_iff {ι : Type} (B : ι → Library O) (T : ι → Core.TypeModel)
    (sep : ∀ i, (B i).Separated) :
    (∃ H : Families O, ∀ i, @Standard _ (T i) (B i) H) ↔
      ∀ i j x y, (B i).name x = (B j).name y →
        HEq (Core.ToHOL.curry x.1.arity ((T i).interpret x.1 x.2))
          (Core.ToHOL.curry y.1.arity ((T j).interpret y.1 y.2)) :=
  Proofs.Logic.HOL4.FromLem.joint_standard_iff B T sep

/-- There is no fixed type-model assumption in the borrowing theorem. -/
theorem realize_types (sep : B.Separated) (T : Core.TypeModel) :
    ∃ H : Families O, @Standard _ T B H :=
  Proofs.Logic.HOL4.FromLem.realize_types sep T

theorem Parameters.assign (P : Parameters B n) (std : Standard B G) (δ : Core.TyEnv n) :
    ∃ H : Families O, Standard B H ∧ params H P.args = δ :=
  Proofs.Logic.HOL4.FromLem.assign std P δ

/-- Reflect semantic consequence. Only the conclusion needs fresh type
symbols. Each premise can be used at every ground instance. -/
theorem reflect (sep : B.Separated) (inj : Function.Injective L.name)
    (E : Set (Core.Sentence F)) (p : Core.Sentence F) (P : Parameters B p.params)
    (h : (room S).Entails (instances L E) (assertion L p P.args)) :
    Silmaril.Inst.Institution.Entails Core.institution (S := F) E p :=
  Proofs.Logic.HOL4.FromLem.reflect sep inj E p P h

/-- A finite internal HOL certificate suffices. Every hypothesis must
come from the supplied Lem premises, including any library equations. -/
theorem entails_of_proves (sep : B.Separated) (inj : Function.Injective L.name) (E : Set (Core.Sentence F))
    (p : Core.Sentence F) (P : Parameters B p.params) (H : List (Sentence S))
    (hyps : ∀ t ∈ H, t ∈ instances L E)
    (proof : HOL.Proves HOL.emptyBound (H.map fun t => t.lower.tm)
      (assertion L p P.args).lower.tm) :
    Silmaril.Inst.Institution.Entails Core.institution (S := F) E p :=
  reflect sep inj E p P fun X h => proves_sound proof X (fun t ht => h t (hyps t ht))

/-- A certificate about the original declarations may additionally use
ground equations of a fresh, closed auxiliary definition. -/
theorem entails_of_proves_definition (sep : B.Separated) (inj : Function.Injective L.name)
    (E : Set (Core.Sentence F)) (p : Core.Sentence F) (P : Parameters B p.params)
    (d : Definition S) (H : List (Sentence d.target))
    (hyps : ∀ t ∈ H, t ∈ (d.presentation (instances L E)).axioms)
    (proof : HOL.Proves HOL.emptyBound (H.map fun t => t.lower.tm)
      ((assertion L p P.args).map d.inclusion).lower.tm) :
    Silmaril.Inst.Institution.Entails Core.institution (S := F) E p :=
  reflect sep inj E p P ((d.conservative _ _).1
    (fun X h => proves_sound proof X (fun t ht => h t (hyps t ht))))

end Silmaril.Logic.HOL4.FromLem
