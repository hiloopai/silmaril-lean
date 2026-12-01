module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SpineAlign.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Spine.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SpineAlign

/-! # Aligning request spines that are not given as shared

The two schedules may run over different effectful spines. Their bodies
must be pure product-calling leaves, so they make no request.

- `spine_align`: valid-equal schedules have equal spines, given two
  hypotheses:
  - the input context has a separated environment;
  - every reply type of the first spine is inhabited.

  The proof fixes one admissible choice model and one separated input.
  Each schedule's pure block is answered at once, and then it either returns
  (`pure`) or issues its next pending request.
  - A return against a request is impossible: the request has an error
    outcome with an empty log, and a return does not.
  - Two requests have equal error outcomes. This gives the same operator and
    the same argument value, and separated symbolic-key injectivity gives
    the same symbolic argument.
  - Only then is the head cancelled, at a reply chosen so that the reply
    context stays separated. For an atom reply this is a code not yet used,
    which needs the reply type to be inhabited.
- `spines_iff`: completeness across spines, by alignment and then
  `Spine.spine_iff`.

Inhabitance is essential. When a reply type is empty, no continuation after
that request is observable. Programs whose later requests differ can then
still be equal, so spine alignment cannot be stated without this hypothesis.

Excluded:
- bodies that make requests or bind further queries;
- request arguments or keys that use a pure answer;
- spines whose replies are not all inhabited.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SpineAlign

open LocallyNameless (AbortEquiv Derivation Pure Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n : Nat}
  {Δ : BoundCtx (Ty α) n}

/-- Valid-equal schedules with pure leaves have equal spines. -/
theorem spine_align (hps : PureSum (α := α) (Φ := Φ) pe)
    (hΔ : ∃ ρ : BoundEnv (CVal α Φ) Δ, Separated ρ) {sp sp' : Spine Φ Δ}
    (hinh : sp.ReplyInhabited) (heff : sp.Effectful pe) (heff' : sp'.Effectful pe)
    (sch : Sched Φ sp) (sch' : Sched Φ sp')
    (hq : ∀ x ∈ sch.allQueries, IsPure pe x.op) (hq' : ∀ x ∈ sch'.allQueries, IsPure pe x.op)
    {body : Tm Empty Φ (sch.bodySize n)} {body' : Tm Empty Φ (sch'.bodySize n)} {D : Ty α}
    (d : Derivation Φ Γ₀ (sch.bodyCtx Δ (.id Δ)) body D)
    (d' : Derivation Φ Γ₀ (sch'.bodyCtx Δ (.id Δ)) body' D)
    (hp : Pure pe body) (hc : ProdCalls (α := α) pe body)
    (hp' : Pure pe body') (hc' : ProdCalls (α := α) pe body')
    (h : ValidAt pe (sch.derivation Δ (.id Δ) d) (sch'.derivation Δ (.id Δ) d')) : sp = sp' :=
  SpineAlignProofs.spine_align hps hΔ hinh heff heff' sch sch' hq hq' d d' hp hc hp' hc' h

/-- Completeness for schedules with pure leaves over possibly different
spines. -/
theorem spines_iff (hps : PureSum (α := α) (Φ := Φ) pe)
    (hΔ : ∃ ρ : BoundEnv (CVal α Φ) Δ, Separated ρ) {sp sp' : Spine Φ Δ}
    (hinh : sp.ReplyInhabited) (heff : sp.Effectful pe) (heff' : sp'.Effectful pe)
    (sch : Sched Φ sp) (sch' : Sched Φ sp')
    (hgood : ∀ x ∈ sch.allQueries, IsPure pe x.op ∧ ¬ ProdTy (instrTrg (τ := Ty α) x.op))
    (hgood' : ∀ x ∈ sch'.allQueries, IsPure pe x.op ∧ ¬ ProdTy (instrTrg (τ := Ty α) x.op))
    {body : Tm Empty Φ (sch.bodySize n)} {body' : Tm Empty Φ (sch'.bodySize n)} {D : Ty α}
    (d : Derivation Φ Γ₀ (sch.bodyCtx Δ (.id Δ)) body D)
    (d' : Derivation Φ Γ₀ (sch'.bodyCtx Δ (.id Δ)) body' D)
    (hp : Pure pe body) (hc : ProdCalls (α := α) pe body)
    (hp' : Pure pe body') (hc' : ProdCalls (α := α) pe body') :
    AbortEquiv pe Γ₀ Δ (sch.term Δ (.id Δ) body) (sch'.term Δ (.id Δ) body') D ↔
      ValidAt pe (sch.derivation Δ (.id Δ) d) (sch'.derivation Δ (.id Δ) d') :=
  SpineAlignProofs.spines_iff hps hΔ hinh heff heff' sch sch' hgood hgood' d d' hp hc hp' hc'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SpineAlign
