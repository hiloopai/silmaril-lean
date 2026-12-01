module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Blocks.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Interleave.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Blocks

/-! # Query blocks of any length around a shared request

- `blocks_normal`: native block replay to request-first form.
  - Setting: an interleaved program `interleaveBlocks q g a s body`, with an
    early block `q`, a request `g(a)`, a late block `s` and a body. Both
    blocks are of any finite length, possibly zero.
  - Result: the program is natively equal to `r ← g(a)` followed by
    `bindQueries K (body.rename (blockSlots K σq σs))`.
  - `K` is any list over `Δ.snoc R` containing the weakened early queries
    along `σq` and the late queries along `σs`. It may repeat queries or
    contain unused ones.
  - `blockSlots` keeps the reply as the reply and sends each body reference
    to the answer of its own query.
  - The proof is uniform by substitution: `bind_beta` for each block, the
    early substitution pushed through the request and the late block, and
    `bind_beta` for `K`. It uses no sequence of exchanges.
- `blocks_iff`: two such programs with the same request, each with its own
  early and late blocks (pure, non-product results) and product-calling
  bodies, are valid-equal exactly when natively equal.
  - Blocks may differ in length or be empty.
  - Keys may repeat within a block or across the request.
  - Both programs replay to one common duplicate-free `K`. Then
    `ReplyQuery.request_lists_iff` applies, with one admissible choice
    model for the whole run.

Excluded: request arguments that use an early answer (`a` is over `Δ`), and
keys that use an earlier answer. Early keys are over `Δ`; late keys are over
`Δ` and the reply. Only one shared request is covered.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Blocks

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n : Nat}
  {Δ : BoundCtx (Ty α) n}

/-- Native replay of query blocks around a request to request-first form. -/
theorem blocks_normal {k l m : Nat} (q : Fin k → Query Φ Δ) (g : Φ)
    (a : Symbol Δ (instrSrc (τ := Ty α) g)) (s : Fin l → Query Φ (Δ.snoc (instrTrg (τ := Ty α) g)))
    (K : Fin m → Query Φ (Δ.snoc (instrTrg (τ := Ty α) g))) (σq : Fin k → Fin m)
    (σs : Fin l → Fin m)
    (hq : ∀ i, K (σq i) = (q i).rename (BoundCtx.Renaming.succ Δ _)) (hs : ∀ i, K (σs i) = s i)
    (hpq : ∀ i, IsPure pe (q i).op) (hps : ∀ i, IsPure pe (s i).op) (hpK : ∀ j, IsPure pe (K j).op)
    {body : Tm Empty Φ (n + k + 1 + l)} {D : Ty α} (d : Derivation Φ Γ₀ (blocksCtx q g s) body D) :
    AbortEquiv pe Γ₀ Δ (interleaveBlocks q g a s body)
      (.let₁ (.op g a.term) (bindQueries K (body.rename (blockSlots K σq σs)))) D :=
  .equiv (BlocksProofs.blocks_normal q g a s K σq σs hq hs hpq hps hpK d)

/-- Completeness for query blocks of any length around one shared request. -/
theorem blocks_iff (hps : PureSum (α := α) (Φ := Φ) pe) {g : Φ} (hg : ¬ IsPure pe g)
    (a : Symbol Δ (instrSrc (τ := Ty α) g)) {k k' l l' : Nat}
    (q : Fin k → Query Φ Δ) (q' : Fin k' → Query Φ Δ)
    (s : Fin l → Query Φ (Δ.snoc (instrTrg (τ := Ty α) g)))
    (s' : Fin l' → Query Φ (Δ.snoc (instrTrg (τ := Ty α) g)))
    (hq : ∀ i, IsPure pe (q i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (q i).op))
    (hq' : ∀ i, IsPure pe (q' i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (q' i).op))
    (hs : ∀ i, IsPure pe (s i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (s i).op))
    (hs' : ∀ i, IsPure pe (s' i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (s' i).op))
    {body : Tm Empty Φ (n + k + 1 + l)} {body' : Tm Empty Φ (n + k' + 1 + l')} {D : Ty α}
    (d : Derivation Φ Γ₀ (blocksCtx q g s) body D) (d' : Derivation Φ Γ₀ (blocksCtx q' g s') body' D)
    (hb : ProdCalls (α := α) pe body) (hb' : ProdCalls (α := α) pe body') :
    AbortEquiv pe Γ₀ Δ (interleaveBlocks q g a s body) (interleaveBlocks q' g a s' body') D ↔
      ValidAt pe (interleaveBlocksDerivation q g a s d) (interleaveBlocksDerivation q' g a s' d') :=
  BlocksProofs.blocks_iff hps hg a q q' s s' hq hq' hs hs' d d' hb hb'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Blocks
