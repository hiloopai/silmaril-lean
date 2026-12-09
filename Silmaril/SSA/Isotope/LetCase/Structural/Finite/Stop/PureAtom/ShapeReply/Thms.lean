module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeReply.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeReply

/-! # Requests with replies of any finite shape

`shape_iff` compares two programs `r ← g(a); t` and `r ← g'(a'); u`, each
sending one effectful request with a reply of any type, whose continuations
are in the fragment at every reply shape (`ShapeFrag`). The continuations
may inspect the reply at any depth (sums of products, products of sums,
...), key pure tests and argue later requests with any of its atoms, and
also use or rebuild the whole reply: at each shape the reply is a symbol
over the shape's atom slots, so the inspections reduce by beta and a whole
use becomes a symbolic argument.

The proof (`ShapeReplyProofs.shape_iff`):
- **One head.** The two pending requests are aligned at a separated
  environment in an admissible choice: same operator and same argument.
- **Shape cancellation** (`shape_cancel`). At every separated environment of
  a shape's context, in the same admissible choice, the pending request is
  cancelled at the reply that is the shape's value there
  (`mrun_open_pull`). No pure operator is pinned for the reply.
- **Per shape.** Both openings compile to control trees, which
  `ClosureProofs.main` compares at the shape's context.
- **Reassembly.** Shape extensionality at the purity test (`shape_ext_at`)
  reassembles the continuations from all shapes, and the request is put
  back by `let` congruence. When the reply type has no shape (it contains an
  unavoidable `empty`), the continuations collapse, and the request stays.

Restrictions: the shape request must be the first effect of both programs
(it is not yet a node of the compiled control trees, so it cannot appear
under earlier cases or requests); each shape's opening must be in `Frag`, so
keys and request arguments there are symbols (no nested pure calls such as
`f(g(x))`), and `abort` is outside. The input context is any bound context,
but its slots of compound type can only be returned: they are neither
inspected nor passed to requests.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

/-- **Completeness for requests with replies of any finite shape.** -/
theorem shape_iff (hps : PureSum (α := α) (Φ := Φ) pe) {d : Nat} {Δ : BoundCtx (Ty α) d}
    {C : Ty α} (g g' : Φ) (a : Symbol Δ (instrSrc (τ := Ty α) g))
    (a' : Symbol Δ (instrSrc (τ := Ty α) g')) {t u : Tm Empty Φ (d + 1)}
    (dt : Derivation Φ Γ₀ (Δ.snoc (instrTrg (τ := Ty α) g)) t C)
    (du : Derivation Φ Γ₀ (Δ.snoc (instrTrg (τ := Ty α) g')) u C)
    (hg : ¬ IsPure pe g) (hg' : ¬ IsPure pe g')
    (ht : ShapeFrag pe Δ g t) (hu : ShapeFrag pe Δ g' u) :
    AbortEquiv pe Γ₀ Δ (.let₁ (.op g a.term) t) (.let₁ (.op g' a'.term) u) C ↔
      ValidAt pe (.let₁ (.op (f := g) a.derivation) dt) (.let₁ (.op (f := g') a'.derivation) du) :=
  ShapeReplyProofs.shape_iff hps g g' a a' dt du hg hg' ht hu

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
