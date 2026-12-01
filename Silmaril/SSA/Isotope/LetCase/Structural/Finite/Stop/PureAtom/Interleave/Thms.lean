module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Interleave.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ReplyQuery.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Interleave

/-! # One pure query on each side of a shared request

- `let_comm`: native commutation of a pure binding with any term `e` that
  does not use its answer. The continuation is read with its two newest
  slots exchanged (`swapTwo`). `e` may be an effectful request. The lemma
  never moves a binding that the request uses: `e` is stated over the
  context without it.
- `interleave_normal`: an interleaved program `interleave p g a s body`
  replays natively to request-first form. The request's argument is over
  `Δ`, and the late query `s` is over `Δ` and the reply but not the early
  answer. The request-first form binds `r ← g(a)`, then the list
  `p⁺, s` over `Δ.snoc R`, then the body with its `x` and `r` slots
  exchanged.
- `interleave_iff`: two such programs with the same request, possibly
  different early and late queries (declared pure, non-product results), and
  product-calling bodies are valid-equal exactly when natively equal.
  - Both replay to request-first form, and validity transfers along the
    replays.
  - `ReplyQuery.request_lists_iff` then applies. One choice model serves the
    whole run, including after the request.
  - A late query equal to the weakened early one is a duplicate within the
    request-first list, which that theorem already handles.

Scope: exactly one early and one late query on each side. Longer lists on
either side of the request, several requests, and keys mentioning earlier
query answers are not covered.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Interleave

open LocallyNameless (AbortEquiv Derivation HasType Pure Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n : Nat}
  {Δ : BoundCtx (Ty α) n}

/-- A pure binding commutes with any term that does not use its answer. -/
theorem let_comm {p e : Tm Empty Φ n} {k : Tm Empty Φ (n + 2)} {X R D : Ty α}
    (pp : Pure pe p) (tp : HasType Φ Γ₀ Δ p X) (te : HasType Φ Γ₀ Δ e R)
    (tk : HasType Φ Γ₀ ((Δ.snoc X).snoc R) k D) :
    AbortEquiv pe Γ₀ Δ (.let₁ p (.let₁ (e.rename Fin.succ) k))
      (.let₁ e (.let₁ (p.rename Fin.succ) (k.rename (swapTwo n)))) D :=
  .equiv (InterleaveProofs.let_comm pp tp te tk)

/-- An interleaved program replays natively to request-first form. -/
theorem interleave_normal (p : Query Φ Δ) (g : Φ) (a : Symbol Δ (instrSrc (τ := Ty α) g))
    (s : Query Φ (Δ.snoc (instrTrg (τ := Ty α) g))) (hp : IsPure pe p.op)
    {body : Tm Empty Φ (n + 3)} {D : Ty α} (d : Derivation Φ Γ₀ (interleaveCtx p g s) body D) :
    AbortEquiv pe Γ₀ Δ (interleave p g a s body)
      (.let₁ (.op g a.term)
        (bindQueries (requestFirstList p g s) (body.rename (Tm.up (swapTwo n))))) D :=
  .equiv (InterleaveProofs.interleave_normal p g a s hp d)

/-- Completeness for one pure query on each side of a shared request. -/
theorem interleave_iff (hps : PureSum (α := α) (Φ := Φ) pe) {g : Φ} (hg : ¬ IsPure pe g)
    (a : Symbol Δ (instrSrc (τ := Ty α) g)) (p p' : Query Φ Δ)
    (s s' : Query Φ (Δ.snoc (instrTrg (τ := Ty α) g)))
    (hp : IsPure pe p.op) (hp' : IsPure pe p'.op) (hs : IsPure pe s.op) (hs' : IsPure pe s'.op)
    (hTp : ¬ ProdTy (instrTrg (τ := Ty α) p.op)) (hTp' : ¬ ProdTy (instrTrg (τ := Ty α) p'.op))
    (hTs : ¬ ProdTy (instrTrg (τ := Ty α) s.op)) (hTs' : ¬ ProdTy (instrTrg (τ := Ty α) s'.op))
    {body body' : Tm Empty Φ (n + 3)} {D : Ty α}
    (d : Derivation Φ Γ₀ (interleaveCtx p g s) body D)
    (d' : Derivation Φ Γ₀ (interleaveCtx p' g s') body' D)
    (hb : ProdCalls (α := α) pe body) (hb' : ProdCalls (α := α) pe body') :
    AbortEquiv pe Γ₀ Δ (interleave p g a s body) (interleave p' g a s' body') D ↔
      ValidAt pe (interleaveDerivation p g a s d) (interleaveDerivation p' g a s' d') :=
  InterleaveProofs.interleave_iff hps hg a p p' s s' hp hp' hs hs' hTp hTp' hTs hTs' d d' hb hb'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Interleave
