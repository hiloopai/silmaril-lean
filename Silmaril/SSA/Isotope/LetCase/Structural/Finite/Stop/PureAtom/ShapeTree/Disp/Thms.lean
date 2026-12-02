module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Pure.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp

/-! # Completeness for uniformly dispatched shape trees

`disp_iff` compares two independently given `DispTree`s: pure tests whose
payloads, of any finite type (pairs, nested sums), are dispatched by shape
on both tags, and effectful requests whose replies are dispatched by shape,
in any finite interleaving and nesting, ending in returns. Repaired native
equivalence coincides with `ValidAt`.

The comparison runs under the symbolic-pin closure `ShapeTreeProofs.SCtx`.
- A test whose typed key is not known is inserted around the other program
  by pure-case eta and compared one shape of one summand at a time under a
  fresh `pinL`/`pinR`, which pins the call to the whole tagged shape symbol.
- A whole-shape pure dispatch `ptest` (`let y = f(arg)` dispatched at every
  shape of a result that is not product-generated) is handled alike: a
  fresh key is inserted by pure-let eta (`eta_let`) and pinned to the whole
  shape symbol (`SCtx.pin`); a known key is pruned by its symbol.
- A test whose typed key is known (for instance re-tested after requests,
  possibly at another depth) is pruned: it is replaced by the known
  injection of a shape symbol, natively (`known_subst`), and reduces to that
  shape's child read through a renaming of the shape's atoms (`relocR`).
  A repeated key is never pinned again, so every pin is fresh and the pins
  are realizable at every separated environment (`SCtx.build`).
- Requests are observed: at a realized environment two requests agree on
  operator and argument, and each reply shape is compared under `req`.
- Returns are reflected generically (`ret_reflect`).

Requirement: declared-pure results are inhabited (`PureInhabited`; they
may contain avoidable `empty`, and `PureSum.inhabited`): the comparator
realizes its pins by one total choice. Restrictions: keys and request
arguments are symbols; leaves are returns;
tests and whole-shape dispatches are on declared-pure calls whose results
are not product-generated; loops are outside.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DispTree

open LocallyNameless (AbortEquiv Derivation)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {d : Nat}
  {Δ : BoundCtx (Ty α) d} {C : Ty α}

/-- Sum-generated pure results are inhabited. -/
theorem _root_.Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PureSum.inhabited
    (hps : PureSum (α := α) (Φ := Φ) pe) : PureInhabited (α := α) (Φ := Φ) pe :=
  ShapeTreeProofs.pureInhabited_of_pureSum hps

/-- **Completeness for uniformly dispatched shape trees.** -/
theorem disp_iff (hpi : PureInhabited (α := α) (Φ := Φ) pe) (X Y : DispTree Φ Δ) (F : X.Fill C)
    (G : Y.Fill C) (hX : X.OpsOK pe) (hY : Y.OpsOK pe) (rX : X.RetOK pe F) (rY : Y.RetOK pe G)
    (d₁ : Derivation Φ Γ₀ Δ (X.term F) C) (d₂ : Derivation Φ Γ₀ Δ (Y.term G) C) :
    AbortEquiv pe Γ₀ Δ (X.term F) (Y.term G) C ↔ ValidAt pe d₁ d₂ :=
  DispTreeProofs.disp_iff hpi X Y F G hX hY rX rY d₁ d₂

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DispTree
