module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Defs
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Bind

/-! # Rank-free completeness with shape requests at any depth

`tree_iff` compares two independently given shape trees (`ShapeTree`): fixed
pure case tests on symbolic keys and effectful requests whose replies, of
any finite type, are dispatched by outer shape, in any finite interleaving
and nesting, ending in returns. The trees may differ arbitrarily: test
order, omitted and repeated tests, test depths, request operators and
arguments, and where requests occur. No shared prefix, branch alignment,
rank or supplied native equivalence is assumed.

`src_iff` does the same for typed source terms with a `ShapeSrc` witness:
returns, pure tests, requests `r ← g(s); k` whose continuation is again a
witness at every reply shape `s.open Γ k`, the beta steps that reduce the
inspections of a shape's value, and sequencing `let x = m in k`. There `m` is
a returning computation (`ShapeComp`: tests, requests with replies of any
shape, nested sequencing, beta steps) ending in symbols, possibly pairs and
injections built from nested reply payloads; `k` is a witness at every shape
of the bound value, so it may inspect the value, key tests and argue
requests with its atoms, and issue requests of any shape. No normalized
tree, equality or per-path replay is supplied: a witness compiles to a
shape tree up to repaired equality (`ShapeTreeProofs.compile`), by
`disp_eta` at each request and by grafting (`ShapeTreeProofs.graft`) at
each `let`: the continuation is placed at the returning leaves of `m`,
read through each returned symbol's shape (`symShape`, `symRen`), after
`bindLetCase`/`bindLet` commute the `let` past the computation's tests and
requests. The computation's effects stay first, and a request with no reply
shape gets no continuation. `abort m`, for a computation `m : empty` (e.g. a
bare request with an empty reply), is read as `let x = m in abort x` by the
repaired empty-sequencing rule (`abort_seq`) and grafted with the vacuous
family of openings of `empty`, so `m`'s effects are kept and nothing
follows. Over a context with a slot of type `empty`, any typed term is a
witness (`ShapeSrc.dead`) and compiles to the return `abort x`
(`dead_collapse`). `let b = f(s) in k`, for a declared-pure `f` whose
result is a sum of two simple summands (atoms or unit, e.g. a Boolean), is
the test node on the key `f(s)` (`pure_node`): `k` is its dispatch, sum
eta moves the call into a `case` on the key, and the inner `case` reduces on
the known injection; later calls of `f(s)` are the same pinned key. This
also holds inside a returning computation (`ShapeComp.pureBind`, by
`bindLet` and `open_let` into `graft`). A bound pure call repeated in its
continuation, in any position, is read as the bound value (`pureReuse`,
`pure_reuse`).

The proof (`ShapeTreeProofs.main`) runs top-down under a typed path closure,
by induction on the number of tests and requests, where a request counts
one more than the sum over its finitely many shapes:
- a test whose key is pinned by the closure is replaced by its known branch
  (`prune_node`: `known_subst`, `caseBeta`, `letBeta`), read over the
  closure through the pinned payload slot;
- a fresh test is inserted around the other program (`case_insert`), and
  both branches are compared under the extended closure, where it is pinned;
- a return against a request differs: the request is observed;
- two requests are aligned from the runs (same operator and argument), then
  their dispatches are exchanged one shape at a time under the closure step
  `PCtx.shapeS` (`shape_step_t`), whose descent cancels the request at the
  shape's value and reifies the dispatch (`disp_reify`), and whose reading
  carries every pin into the branch (`disp_bsubst`); each shape recurses;
- two returns are compared as pure product-calling bodies; an empty context
  collapses below the closure. A request whose reply type has no shape is
  still observed.

Restrictions: keys and request arguments are symbols (no nested calls such
as `f(g(x))`); leaves are returns (pure, product-calling bodies); bound
computations return symbols or the whole reply of a bare request; a pure
call result can be bound only when its type is a sum of atoms or unit
(`Simple`), so compound pure payloads (products, nested sums) are not
inspected here (a proof-level symbolic-pin closure exists, see
`ShapeTree.Pin.Example`, but is not part of this comparator), and nested or non-symbol call arguments are covered only as a
repeat of a bound pure call; `abort` only on a
computation of type `empty` or in a dead context; a bound input slot of
compound type is inspected only through `OpenPair` (`ShapeTree.Open`); loops are outside
LetCase. The witnesses carry
their typing premises where a type is chosen (a returned injection fixes
only one summand).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {d : Nat}
  {Δ : BoundCtx (Ty α) d} {C : Ty α}

/-- **Rank-free completeness for two independent shape trees.** -/
theorem tree_iff (hps : PureSum (α := α) (Φ := Φ) pe) (X Y : ShapeTree Φ Δ) (F : X.Fill C)
    (G : Y.Fill C) (hX : X.OpsOK pe) (hY : Y.OpsOK pe) (rX : X.RetOK pe F) (rY : Y.RetOK pe G)
    (d₁ : Derivation Φ Γ₀ Δ (X.term F) C) (d₂ : Derivation Φ Γ₀ Δ (Y.term G) C) :
    AbortEquiv pe Γ₀ Δ (X.term F) (Y.term G) C ↔ ValidAt pe d₁ d₂ :=
  ShapeTreeProofs.tree_iff hps X Y F G hX hY rX rY d₁ d₂

/-- **Completeness for source terms with shape requests.** -/
theorem src_iff (hps : PureSum (α := α) (Φ := Φ) pe) {t u : Tm Empty Φ d}
    (e₁ : Derivation Φ Γ₀ Δ t C) (e₂ : Derivation Φ Γ₀ Δ u C)
    (ht : ShapeSrc pe Δ C t) (hu : ShapeSrc pe Δ C u) :
    AbortEquiv pe Γ₀ Δ t u C ↔ ValidAt pe e₁ e₂ :=
  ShapeTreeProofs.src_iff hps e₁ e₂ ht hu

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
