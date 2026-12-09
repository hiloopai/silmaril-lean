module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.Src.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Pure.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.Src

/-! # Completeness for source terms with compound pure payloads

`dispSrc_iff` compares two independently given `DispSrc` terms: pure tests
`case f(s) of …` and bound pure results `let q = f(s) in k` whose summands
are of any finite type (pairs, nested sums), inspected at every shape or
used whole, together with shape requests, sequencing through returning
computations (`DispComp`), beta steps, aborts and dead contexts. Each term
compiles node by node to a `DispTree` (`DispSrcProofs.compile`: `disp_eta`
and `disp_congr` for tests and requests, `sum_eta` and dispatch reading for
bound pure results, and grafting for sequencing), and `DispTree.disp_iff`
compares the trees.

Request arguments are canonical symbolic values (`Free`), so atom and
product outputs of declared-pure calls may be passed, nested, to requests;
a pure bind is a `beta` step. Pure test keys are calls on such values too
(`case test(hash(x))`, `let q = test(hash(x)) in …`). A product-valued pure
call may be destructured (`pureLet₂`), and any pure subterm, such as a
sum-valued call nested in an argument or key, may be lifted to a `let`
(`unbeta`) and inspected by `pureBind`. Not covered: a whole
`ShapeSrc` subterm, whose atom-summand tests are not shape openings, is not
embedded (`ShapeTree.src_iff` covers those terms on their own); loops.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DispSrc

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {d : Nat}
  {Δ : BoundCtx (Ty α) d} {C : Ty α}

/-- **Completeness for source terms with compound pure payloads.** -/
theorem dispSrc_iff (hps : PureSum (α := α) (Φ := Φ) pe) {t u : Tm Empty Φ d}
    (e₁ : Derivation Φ Γ₀ Δ t C) (e₂ : Derivation Φ Γ₀ Δ u C)
    (ht : DispSrc pe Δ C t) (hu : DispSrc pe Δ C u) :
    AbortEquiv pe Γ₀ Δ t u C ↔ ValidAt pe e₁ e₂ :=
  DispSrcProofs.dispSrc_iff hps e₁ e₂ ht hu

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DispSrc
