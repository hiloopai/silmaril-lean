module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Spine.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Blocks.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Spine

/-! # Query blocks scheduled along a shared request spine

The spine is a finite sequence of effectful requests whose arguments may use
earlier replies.

- `spine_normal`: a schedule `sch.term` places fixed query blocks before
  each request and after the last. Each block's keys are over the replies
  available at its position.
  - The schedule is natively equal to its spine of requests followed by any
    list `K` locating every block query (`sch.Sel K`), and then the body read
    along `sch.slots`.
  - `sch.slots` keeps every reply and sends every pure answer to the answer
    of its query in `K`.
  - The proof is one induction on the schedule. A typed substitution that is
    the identity on the reply slots is pushed through every block (`bind_beta`
    and `bind_bsubst`) and every request.
- `spine_cancel`: every request head of a shared effectful spine cancels from
  `ChoiceRuns`, in the same admissible choice model, at every sequence of
  replies.
- `spine_iff`: two schedules over the same effectful spine, with their own
  blocks and product-calling bodies, are valid-equal exactly when natively
  equal.
  - Blocks may differ in length, placement or repetition.
  - Both replay to one duplicate-free list over the final reply context.
  - Validity transfers along the replays. The spine heads cancel one by one,
    and `ReplyQuery.lists_reflect_runs` applies.

Excluded:
- request arguments and query keys that use a pure answer;
- spines that differ between the two programs;
- requests or pure queries inside the body.
Bodies may use every reply and every pure answer.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Spine

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n : Nat}
  {Δ : BoundCtx (Ty α) n}

/-- Native replay of a schedule to request-first form. -/
theorem spine_normal {sp : Spine Φ Δ} (sch : Sched Φ sp)
    (hpure : ∀ x ∈ sch.allQueries, IsPure pe x.op)
    {M : Nat} (K : Fin M → Query Φ sp.finalCtx) (sel : sch.Sel K) (hpK : ∀ j, IsPure pe (K j).op)
    {body : Tm Empty Φ (sch.bodySize n)} {D : Ty α}
    (d : Derivation Φ Γ₀ (sch.bodyCtx Δ (.id Δ)) body D) :
    AbortEquiv pe Γ₀ Δ (sch.term Δ (.id Δ) body)
      (sp.requests (bindQueries K (body.rename (sch.slots K sel
        (fun x => (answerWeaken sp.finalCtx K).toFun (sp.weaken.toFun x)))))) D :=
  .equiv (SpineProofs.spine_normal sch hpure K sel hpK d)

/-- A shared effectful spine cancels at every sequence of replies. -/
theorem spine_cancel (sp : Spine Φ Δ) (heff : sp.Effectful pe) {t u : Tm Empty Φ sp.size}
    {D : Ty α} {d : Derivation Φ Γ₀ sp.finalCtx t D} {e : Derivation Φ Γ₀ sp.finalCtx u D}
    (h : ChoiceRuns pe (sp.requestsDerivation d) (sp.requestsDerivation e)) : ChoiceRuns pe d e :=
  SpineProofs.spine_cancel sp heff h

/-- Completeness for query blocks scheduled along a shared request spine. -/
theorem spine_iff (hps : PureSum (α := α) (Φ := Φ) pe) {sp : Spine Φ Δ}
    (heff : sp.Effectful pe) (sch sch' : Sched Φ sp)
    (hgood : ∀ x ∈ sch.allQueries ++ sch'.allQueries,
      IsPure pe x.op ∧ ¬ ProdTy (instrTrg (τ := Ty α) x.op))
    {body : Tm Empty Φ (sch.bodySize n)} {body' : Tm Empty Φ (sch'.bodySize n)} {D : Ty α}
    (d : Derivation Φ Γ₀ (sch.bodyCtx Δ (.id Δ)) body D)
    (d' : Derivation Φ Γ₀ (sch'.bodyCtx Δ (.id Δ)) body' D)
    (hb : ProdCalls (α := α) pe body) (hb' : ProdCalls (α := α) pe body') :
    AbortEquiv pe Γ₀ Δ (sch.term Δ (.id Δ) body) (sch'.term Δ (.id Δ) body') D ↔
      ValidAt pe (sch.derivation Δ (.id Δ) d) (sch'.derivation Δ (.id Δ) d') :=
  SpineProofs.spine_iff hps heff sch sch' hgood d d' hb hb'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Spine
