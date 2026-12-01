module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Ragged.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeepSeg.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Ragged

/-! # Segments that may return or request, at different depths

`ragged_iff` compares two independently given programs. Each is a test tree
of fixed pure tests over its input, whose leaves are residuals of
`raggedKit pe k`, with its own bound `k`. After each segment, each branch
either:
- returns: a typed body that is pure with product-free calls, whose run
  returns without any request; or
- issues one effectful request, whose argument may use earlier payloads and
  replies, then runs its own next segment over the reply.

There is no synchronized cut: branches and programs may stop at different
depths. Terminal request spines are unrolled into request steps with empty
intervening segments (`unroll`, keeping the body and derivation), so no
effectful terminal grammar remains.

The proof is by induction on the bound, reusing the lawful residual replay
of `deep_iff` at each segment. At a reachable common-basis leaf, in one
compatible admissible choice at a separated environment:
- a return against a request: the return's run is a value, the request's
  is pending, and these differ;
- two requests: heads are compared and cancelled across the reply, then the
  next segments are compared at the child context;
- two returns: compared as product-calling bodies.
A context without any environment collapses natively. An empty reply
collapses only the continuation after the request; the request itself
stays observable. Lifting to a larger bound keeps the body and derivation,
so programs with different bounds are compared at the larger bound.

Remaining restrictions:
- **Fixed tests per segment.** Each segment's keys are given in advance over
  its entry context. Adaptive tests keyed by payloads selected within the
  same segment are not covered.
- **Phase freshness.** Keys of a segment after a request must mention its
  reply (`UsesTop`). A later segment cannot re-test an earlier key alone.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (AbortEquiv Derivation Pure Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {d : Nat}
  {Δ : BoundCtx (Ty α) d} {C : Ty α}

/-- **Completeness for segments that may return or request, at different
depths.** -/
theorem ragged_iff (hps : PureSum (α := α) (Φ := Φ) pe) (k k' : Nat) (T T' : TestTree Φ Δ Δ)
    (F : T.LFill (raggedKit (C := C) pe k)) (F' : T'.LFill (raggedKit (C := C) pe k'))
    (hP : T.TestsPure pe) (hP' : T'.TestsPure pe) (hF : T.LOK _ F) (hF' : T'.LOK _ F') :
    AbortEquiv pe Γ₀ Δ (T.term (BoundCtx.Renaming.id Δ) (T.toFillL _ F))
        (T'.term (BoundCtx.Renaming.id Δ) (T'.toFillL _ F')) C ↔
      ValidAt pe (T.derivation (BoundCtx.Renaming.id Δ) (T.toFillL _ F))
        (T'.derivation (BoundCtx.Renaming.id Δ) (T'.toFillL _ F')) :=
  RaggedProofs.ragged_iff hps k k' T T' F F' hP hP' hF hF'

/-- Unrolling a terminal spine keeps its body and derivation. -/
theorem unroll_body {n : Nat} {Γ : BoundCtx (Ty α) n} (sp : Spine Φ Γ) (body : Tm Empty Φ sp.size)
    (d : Derivation Φ Γ₀ sp.finalCtx body C) :
    (⟨(raggedKit pe sp.depth).term (unroll pe sp body d),
        (raggedKit pe sp.depth).deriv (unroll pe sp body d)⟩ : LeafBody Φ Γ C) =
      ⟨sp.requests body, sp.requestsDerivation d⟩ :=
  RaggedProofs.unroll_body sp body d

/-- An effectful spine with a pure product-calling body unrolls to an `ok`
residual. -/
theorem unroll_ok {n : Nat} {Γ : BoundCtx (Ty α) n} (sp : Spine Φ Γ) (body : Tm Empty Φ sp.size)
    (d : Derivation Φ Γ₀ sp.finalCtx body C) (he : sp.Effectful pe) (hp : Pure pe body)
    (hc : ProdCalls (α := α) pe body) : (raggedKit pe sp.depth).ok (unroll pe sp body d) :=
  RaggedProofs.unroll_ok sp body d he hp hc

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
