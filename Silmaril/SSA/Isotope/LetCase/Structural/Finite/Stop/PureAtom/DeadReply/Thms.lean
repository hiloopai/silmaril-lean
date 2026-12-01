module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeadReply.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SpineAlign.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeadReply

/-! # Request spines with empty replies

- `dead_collapse`: in a context with no environment of the separating model,
  any two typed terms are natively equal. Some slot type then has no value.
  The mixed reflection at an arbitrary bound context, with its existing
  shape extensionality and empty eliminator, applies with a vacuous premise.
- `separated_or_dead`: a context has either a separated environment or no
  environment at all.
- `agree_of_validAt` is the reachable-prefix theorem. Two valid-equal
  schedules with pure product-calling leaves agree (`Spine.Agree`): they
  issue the same requests until both end or until a shared request whose
  reply type is empty.
  - The proof works in one admissible choice model at one separated input.
  - It compares reached heads by their error outcomes and recovers the
    argument by separated key injectivity.
  - It cancels a head only once the heads are shown equal, and stops at the
    first empty reply.
- `spines_iff_dead`: completeness for such schedules over any effectful
  spines, with no inhabitance hypothesis.
  - With no separated input, both programs collapse natively.
  - Otherwise the spines agree. Agreeing heads are matched natively by
    request congruence, a dead suffix collapses, and a common end reflects
    as before.

An empty reply is not a missing request: the shared request is still issued
and observable, and only its continuation is dead.

Excluded:
- bodies that make requests or bind further queries;
- request arguments or keys that use a pure answer.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeadReply

open LocallyNameless (AbortEquiv Derivation Pure Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n : Nat}
  {Δ : BoundCtx (Ty α) n}

/-- Without any environment, typed terms are natively equal. -/
theorem dead_collapse (hΓ : ∀ _ : BoundEnv (CVal α Φ) Δ, False) {t u : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ Δ t A) (e : Derivation Φ Γ₀ Δ u A) : AbortEquiv pe Γ₀ Δ t u A :=
  DeadReplyProofs.dead_collapse hΓ d e

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem separated_or_dead (Γ : BoundCtx (Ty α) n) :
    (∃ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ) ∨ (∀ _ : BoundEnv (CVal α Φ) Γ, False) :=
  DeadReplyProofs.separated_or_dead Γ

/-- Valid-equal schedules with pure leaves agree up to the first empty reply. -/
theorem agree_of_validAt (hps : PureSum (α := α) (Φ := Φ) pe)
    (hΔ : ∃ ρ : BoundEnv (CVal α Φ) Δ, Separated ρ) {sp sp' : Spine Φ Δ}
    (heff : sp.Effectful pe) (heff' : sp'.Effectful pe) (sch : Sched Φ sp) (sch' : Sched Φ sp')
    (hgood : ∀ x ∈ sch.allQueries, IsPure pe x.op ∧ ¬ ProdTy (instrTrg (τ := Ty α) x.op))
    (hgood' : ∀ x ∈ sch'.allQueries, IsPure pe x.op ∧ ¬ ProdTy (instrTrg (τ := Ty α) x.op))
    {body : Tm Empty Φ (sch.bodySize n)} {body' : Tm Empty Φ (sch'.bodySize n)} {D : Ty α}
    (d : Derivation Φ Γ₀ (sch.bodyCtx Δ (.id Δ)) body D)
    (d' : Derivation Φ Γ₀ (sch'.bodyCtx Δ (.id Δ)) body' D)
    (hp : Pure pe body) (hc : ProdCalls (α := α) pe body)
    (hp' : Pure pe body') (hc' : ProdCalls (α := α) pe body')
    (h : ValidAt pe (sch.derivation Δ (.id Δ) d) (sch'.derivation Δ (.id Δ) d')) : sp.Agree sp' :=
  DeadReplyProofs.agree_of_validAt hps hΔ heff heff' sch sch' hgood hgood' d d' hp hc hp' hc' h

/-- Completeness across spines, with dead replies and no inhabitance
hypothesis. -/
theorem spines_iff_dead (hps : PureSum (α := α) (Φ := Φ) pe) {sp sp' : Spine Φ Δ}
    (heff : sp.Effectful pe) (heff' : sp'.Effectful pe) (sch : Sched Φ sp) (sch' : Sched Φ sp')
    (hgood : ∀ x ∈ sch.allQueries, IsPure pe x.op ∧ ¬ ProdTy (instrTrg (τ := Ty α) x.op))
    (hgood' : ∀ x ∈ sch'.allQueries, IsPure pe x.op ∧ ¬ ProdTy (instrTrg (τ := Ty α) x.op))
    {body : Tm Empty Φ (sch.bodySize n)} {body' : Tm Empty Φ (sch'.bodySize n)} {D : Ty α}
    (d : Derivation Φ Γ₀ (sch.bodyCtx Δ (.id Δ)) body D)
    (d' : Derivation Φ Γ₀ (sch'.bodyCtx Δ (.id Δ)) body' D)
    (hp : Pure pe body) (hc : ProdCalls (α := α) pe body)
    (hp' : Pure pe body') (hc' : ProdCalls (α := α) pe body') :
    AbortEquiv pe Γ₀ Δ (sch.term Δ (.id Δ) body) (sch'.term Δ (.id Δ) body') D ↔
      ValidAt pe (sch.derivation Δ (.id Δ) d) (sch'.derivation Δ (.id Δ) d') :=
  DeadReplyProofs.spines_iff_dead hps heff heff' sch sch' hgood hgood' d d' hp hc hp' hc'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeadReply
