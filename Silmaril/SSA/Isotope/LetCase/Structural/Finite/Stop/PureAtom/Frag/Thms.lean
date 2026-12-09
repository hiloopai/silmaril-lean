module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Closure.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag

/-! # Compiling loop-free LetCase syntax to control trees

- `compile`: every well-typed term of `Frag` is natively equal to a typed
  control tree whose case operations are pure, requests effectful and
  leaves returns. Cases on `f(s)` become case nodes, `let r = g(s)` becomes
  a request node, `let (x, y) = g(s)` a pair request node, a pure `let` is
  removed by native `letBeta`, and a pure product-calling term is a return
  leaf. `let r = g(s) in let (x, y) = r in k` becomes the same pair request
  node by `bindPair`; `k` is typed without `r` by substituting the pair of
  components for it (`typed_split`). An effectful `case g(s) of …` becomes
  a sum request node, and `let r = g(s) in case r of …` the same node by
  `bindCase`; each branch is typed without `r` by substituting `inl x` or
  `inr y` (`typed_under`).
- `let x = m in k` with a bound computation `m` (`Comp`) is normalized by
  `bind_tree`. The continuation, compiled first, is pushed through `m`'s
  cases (`bindLetCase`), requests and nested lets (`bindLet`), pair
  requests (`bindLetPair`), sum requests (`bindLetCase`), and pure lets
  (beta). At each return the returned symbol is substituted into it (a
  symbolic substitution, `treeSubst`). A case on a built injection and a
  `let₂` of a pair literal reduce by `caseBetaL`/`caseBetaR` and `pairBeta`.

The continuation restriction comes from the keys. Case keys and request
arguments are symbols, so the value substituted for `x` must keep them
symbols: `Comp` returns must be symbols. A bound computation returning a
pure call result, used by the continuation as a key or argument, is not
covered.
- `frag_iff`: `AbortEquiv ↔ ValidAt` for any two typed terms of the
  fragment, through `ctl_iff`. No rank, freshness or avoidance condition.
- `frag_tree`, `tree_iff`: a fixed test tree with residuals of a fragment
  kit is in the fragment. Returns, terminal spines, request steps and their
  sums are fragment kits (`fragKit_*`), so programs of `raggedKit`,
  `phaseKit`, `segKit` and `oneKit` compare with each other, across kits
  and depths.

On "adaptive" keys: a case key is a symbol over the current context. It may
use any atom payload of an earlier case in the same segment
(`Frag.Example`), any atom component of an earlier pair reply
(`Frag.Pair`), or the atom payload of an earlier sum reply (`Frag.Sum`), so
payload- and reply-dependent keys are covered.
Not covered, blocking full loop-free LetCase:
- branching or destructuring on a value that is not a pure call, a literal,
  or a request reply observed once at its request: notably a nested
  observation of a pair component or sum payload that is itself a pair or
  a sum, and `let₂`/`case` of a reply that is also used whole afterwards.
  Control-tree cases are on pure calls and fresh replies only; a pair
  request binds the two components and a sum request the payload only;
- keys or request arguments that are not symbols, such as nested calls
  `f(g(x))`, or results of pure calls bound and then used as keys;
- bound computations returning non-symbols that the continuation consumes
  in keys or arguments;
- `abort`;
- loops (LetIter).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (AbortEquiv Derivation Equiv HasType Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {C : Ty α}

/-- **Compilation.** -/
theorem compile {n : Nat} {Γ : BoundCtx (Ty α) n} {t : Tm Empty Φ n} (h : Frag pe Γ t)
    (ht : HasType Φ Γ₀ Γ t C) :
    ∃ T : ControlTree Φ Γ, ∃ F : T.Fill C, Equiv pe Γ₀ Γ t (T.term F) C ∧ T.OpsOK pe ∧ T.RetOK pe F :=
  FragProofs.compile h ht

/-- **Completeness for the fragment.** -/
theorem frag_iff (hps : PureSum (α := α) (Φ := Φ) pe) {d : Nat} {Δ : BoundCtx (Ty α) d}
    {t u : Tm Empty Φ d} (e₁ : Derivation Φ Γ₀ Δ t C) (e₂ : Derivation Φ Γ₀ Δ u C)
    (ht : Frag pe Δ t) (hu : Frag pe Δ u) :
    AbortEquiv pe Γ₀ Δ t u C ↔ ValidAt pe e₁ e₂ :=
  FragProofs.frag_iff hps e₁ e₂ ht hu

theorem frag_tree {K : LeafKit Φ C} (hK : FragKit pe K) {d : Nat} {Δ : BoundCtx (Ty α) d}
    {n : Nat} {Γ : BoundCtx (Ty α) n} (T : TestTree Φ Δ Γ) (W : BoundCtx.Renaming Δ Γ)
    (F : T.LFill K) (hP : T.TestsPure pe) (hF : T.LOK K F) : Frag pe Γ (T.term W (T.toFillL K F)) :=
  FragProofs.frag_tree hK T W F hP hF

theorem fragKit_ret : FragKit pe (retKit (Φ := Φ) (C := C) pe) := FragProofs.fragKit_ret
theorem fragKit_spine : FragKit pe (spineKit (Φ := Φ) (C := C) pe) := FragProofs.fragKit_spine
theorem fragKit_ragged (k : Nat) : FragKit pe (raggedKit (Φ := Φ) (C := C) pe k) :=
  FragProofs.fragKit_ragged k
theorem fragKit_phase (rk : Φ → Nat) (d k : Nat) : FragKit pe (phaseKit (Φ := Φ) (C := C) pe rk d k) :=
  FragProofs.fragKit_phase rk d k
theorem fragKit_seg (k : Nat) : FragKit pe (segKit (Φ := Φ) (C := C) pe k) := FragProofs.fragKit_seg k
theorem fragKit_one {K0 : LeafKit Φ C} (h0 : FragKit pe K0) : FragKit pe (oneKit K0 pe) :=
  FragProofs.fragKit_one h0

/-- **Completeness across kits.** -/
theorem tree_iff (hps : PureSum (α := α) (Φ := Φ) pe) {K K' : LeafKit Φ C} (hK : FragKit pe K)
    (hK' : FragKit pe K') {d : Nat} {Δ : BoundCtx (Ty α) d} (T T' : TestTree Φ Δ Δ)
    (F : T.LFill K) (F' : T'.LFill K') (hP : T.TestsPure pe) (hP' : T'.TestsPure pe)
    (hF : T.LOK K F) (hF' : T'.LOK K' F') :
    AbortEquiv pe Γ₀ Δ (T.term (BoundCtx.Renaming.id Δ) (T.toFillL K F))
        (T'.term (BoundCtx.Renaming.id Δ) (T'.toFillL K' F')) C ↔
      ValidAt pe (T.derivation (BoundCtx.Renaming.id Δ) (T.toFillL K F))
        (T'.derivation (BoundCtx.Renaming.id Δ) (T'.toFillL K' F')) :=
  FragProofs.tree_iff hps hK hK' T T' F F' hP hP' hF hF'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
