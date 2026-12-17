# Which names must an SC loop retain?

**On the standard heap, both loops diverge at the same observer
endpoints. Only forward inclusion of infinitely marked runs remains open.**
If it fails, one observer distinguishes two inputs of the *same source
loop* that differ by swapping just one private name. Every finite history
still agrees. These are consequences of the typed square, with no bound
on feedback or on the number of live threads.

**Neel Krishnaswami**, [*ssa-v2*][notice], `notes/concurrent/equations.md`
§4.6 and `notes/concurrent/refinement.md` §§4.3, 4.12–4.13 at
`2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. His [designated calculus][release]
defines the question. The new proofs use his pool system and adapt
`SC/Thread/PoolLoopCong4.lean through PoolLoopCong6.lean` from `lean/SSA`. His
[run-level rule][run] requires `KeepsNames`. The revisions through
`689b6d0ecb6b53ec173fd19382d91d3a749f3f63` leave the general pool
rule open. The results below concern the four observations of `poolEq`.
They do not assert the additional joint-deadlock test of `poolEqR`.

The [comparison on runs](run-uniformity.md) treats the revised law table,
proves transfer of joint deadlock and reduces the marked-run question
to delay bounds on finite schedules.

## Fixed premises and results

Import [`Silmaril.SSA.Refinement.UniformSwap.Standard.Thms`][std].
The namespace is `SSA.Designated.SC.Std`. Take the four unrestricted
partial typings of the common exit `s`, the bodies `t` and `t'`, and
the pure map `h`. Take the **outer** square from `CDerOn` with the
standard specifications, effects and axioms. [`UniformDer.Rules`][rules]
excludes just unrestricted outer `fixUnif`. The square equates running
`t` and mapping its backedge with mapping the input and running `t'`.
See [the judgement and quantifiers][typed].

Write `u = fix s t` and `v = h.ssubst (fix s t')`. For an admitted
input `x`, write `γ` for the parameters, `p` for the owned part and
`y` for the result of `h`. An atom is *private* here if it is in
`supp x` but outside `supp γ ∪ supp y ∪ supp p`. The observer can know it.

| Theorem | Result |
| --- | --- |
| `fixUnif_divAt` | For every named, fitting start and every observer state, `DivAt` agrees for `u` and `v`. The observer can move before the autonomous divergence. |
| `fixUnif_histories` | The literal finite observer word transfers both ways for termination, coverage and divergence. From `v` to `u`, each marked path also has [one coherent match][paths]. |
| `fixUnif_failure_iff` | Failure of the equation is equivalent to [`SeparatesSwap`][sep]. Start a single thread at `x` or at the input with one private atom swapped for an atom fresh for `γ,x,p`. Both inputs admit **the same part and obligation** and have image `y`. Both atoms are known at the start. In some such test, finite histories agree both ways, one linked marked path exists at `x`, and no marked path exists at the swapped input. |
| `fixUnif_iff_no_marked` | Equivalently, failure requires one fixed good pool, possibly with live siblings, and one fixed named observer that [isolates][entry] a private atom. The pool accepts at `x` but rejects **every** replacement fresh for the entire known set. Each replacement is added to that set. |
| `fixUnif_iff_retains` | Equality holds exactly when `supp y` contains [`critical u γ x p`][crit] at every admitted input. This finite set is independent of `h` and `t'`. [`critical_subset`][bound] bounds it by any nominal support of the source tree. Membership is noncomputable in this construction. |

## Why the reductions work

1. [`withExit_square`][exit] puts the actual exit inside both rounds.
   [`thread_choices`][finite] counts nominal outcomes. Allocation binds
   its fresh name. Read, write and free have at most one outcome, as
   does functional observation. Binary `flip` is allowed. The [designated
   machine][ghost] faults on the remaining ghost instructions. Thus a
   supported good pool has finitely many internal successors up to
   permutations fixing known names. The [divergence limit theorem][limit]
   supplies a single autonomous run or a reachable bottom. The [older
   machine with unrestricted inhale][inhale] lacks this branching bound.
2. For arbitrary designated SC machines, [`feedback_iff_no_isolation`][generic]
   uses two tests, autonomous divergence with the observer halted and an
   infinitely marked run. Without isolation, [`reserve_at`][reserve]
   successively swaps lost names while preserving acceptance, image and
   part. At the first resumption choose the reserve outside the entire
   finite prefix. Replay the prefix with those names known from the start,
   then split the modified pool and resume the siblings. The square can
   now transfer the round. Each coinductive stage for marks either supplies
   an infinite run or advances through an actual marked move. This uses
   neither a global reserve nor a preserved ghost index.
3. Conversely, equality through `v` makes the two source inputs equivalent.
   Contextual replacement rules out isolation in a good pool. Under finite
   branching, [`isolates_iff_marked`][branch] eliminates autonomous isolation
   even in that pool. [`fiber_histories`][fiber] matches finite words on any
   two admitted inputs with the same part, obligation and image. These
   words record the endpoint states, labels, marks and names made by the
   observer. Internal steps and additional names learned can differ.

**Limit.** Finite branching of pool steps does not bound the delay
before a mark or the choices of an observer. A limit of finite witnesses
can keep stepping without reaching the next mark. The proof uses the
fixed derivation via its semantic square. Whether those axioms preclude
`SeparatesSwap` remains unresolved, including for programs without
`flip`. The [history counterexample][negative] uses a different machine
with unbounded rank choice and a semantic square. It supplies no
standard-heap derivation. No fairness assumption or new rule is added.

## Reproduce

The first test uses a [threaded square][fresh] with no inner derivation,
source variant or preserved ghost index. The projection discards each
fresh child ID. The second test detects isolation on the separate
history machine. Save the Lean block as `Client.lean` in a temporary
directory, set `d` to its absolute path and run from the project root.

```sh
p=Silmaril.SSA.Refinement
make check CHECK_TARGETS="+$p.UniformSwap.Standard.Thms +$p.UniformReserve.Fresh.Thms +$p.Uniform.Labels.Thms"
lake env lean -R "$d" -DautoImplicit=false -DwarningAsError=true -o "$d/Client.olean" "$d/Client.lean"
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" leanchecker --fresh Client' sh "$d"
```

```lean
module
import Silmaril.SSA.Refinement.UniformSwap.Standard.Thms
import Silmaril.SSA.Refinement.UniformReserve.Fresh.Thms
import Silmaril.SSA.Refinement.Uniform.Labels.Thms

namespace SSA.Designated.SC.Std.UniformReserve.Fresh
open _root_.SSA.Std _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.UniformSwap
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

theorem critical_empty (x : (model ℕ).lab key) (p : Part ℕ (Heap ℕ) (thr ℕ).Fml) :
    critical loopL () x p = ∅ := by
  apply Finset.subset_empty.mp
  apply critical_subset equivariantD16 Heap.w1
  intro π _
  have e : π • loopL.den () x = loopL.den () (π • x) := CTm.den_smul π loopL () x
  rw [e]
  exact (sameLoop _ 0).trans (sameLoop _ 0).symm

private theorem dh : CDer (specs ℕ) (eff ℕ) (ax ℕ) (.lab .part K erase M) := by
  refine CDer.lam (𝓔 := eff ℕ) (ε := Fx.none) .part ?_
  exact .app .part (.stoup .part) .unit (Fx.le_refl _)

example : CEqLab (poolEq ℕ) K loopL loopR M := by
  apply (fixUnif_iff_retains (s := ForgetLocation.exit) (t := source) (t' := target)
    (.lam (.app .unit .stoup)) (.stoup .part) step.toCDer (.snd .part (.stoup .part)) dh square).mpr
  rintro ⟨⟩ x q y _ _
  rw [critical_empty]
  exact Finset.empty_subset _

example {x : (model ℕ).lab key} {q : LPart ℕ (Heap ℕ) (thr ℕ).Fml}
    {D : Finset ℕ} (dx : supp (𝔸 := ℕ) () ∪ supp x ⊆ D)
    {E : Pool.Env ℕ (Heap ℕ) (thr ℕ).Fml ((model ℕ).lab ForgetLocation.void)}
    [MulAction (FinPerm ℕ) E.Q] {z z' : E.Q} {i : ℕ} {U : Tbl ℕ (Heap ℕ) (thr ℕ).Fml}
    (st : Start E D U i q.1 none z)
    (fit : Fits (thr ℕ).sem (Cfg.one U i (loopL.den () x) q.1 none) (E.part z)) :
    DivAt (model ℕ).Mt (thr ℕ).sem E D (Cfg.one U i (loopL.den () x) q.1 none) z z' ↔
      DivAt (model ℕ).Mt (thr ℕ).sem E D (Cfg.one U i (loopR.den () x) q.1 none) z z' :=
  fixUnif_divAt (s := ForgetLocation.exit) (t := source) (t' := target)
    (.lam (.app .unit .stoup)) (.stoup .part) step.toCDer (.snd .part (.stoup .part))
    dh square (γ := ()) (q := q) trivial dx st fit

end SSA.Designated.SC.Std.UniformReserve.Fresh

namespace SSA.Refinement.Uniform.Labels
open _root_.SSA.Designated.Ref.UniformSwap

example : IsolatedInput M feedbackL erase := by
  by_contra h
  apply feedbackNe
  exact (feedback_iff_no_isolation equivariant noInvent w1 localAct pureErase
    validExit validSource validTarget validErase roundEq).mpr h

end SSA.Refinement.Uniform.Labels
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[release]: ../krishnaswami-designations.md
[run]: ../../../../Silmaril/SSA/KrishnaswamiPoolContexts/Thread/PoolUnifEqR/Thms.lean
[std]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Standard/Thms.lean
[rules]: ../../../../Silmaril/SSA/Refinement/UniformDer/Syntax/Defs.lean
[typed]: uniform-derivations.md
[paths]: uniform-reserve.md
[sep]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Paths/Defs.lean
[entry]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Entry/Defs.lean
[crit]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Footprint/Defs.lean
[bound]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Footprint/Thms.lean
[exit]: ../../../../Silmaril/SSA/Refinement/UniformDer/Finite/Thms.lean
[finite]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Choices/Thms.lean
[ghost]: ../../../../Silmaril/SSA/KrishnaswamiDec16/Par/GhostOnly/Defs.lean
[limit]: ../../../../Silmaril/SSA/LocalDivergence/Orbits/Thms.lean
[inhale]: ../../guides/ssa-local-divergence.md
[generic]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Typed/Thms.lean
[reserve]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Entry/Thms.lean
[branch]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Branching/Thms.lean
[fiber]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Paths/Thms.lean
[negative]: outer-uniformity.md
[fresh]: ../../../../Silmaril/SSA/Refinement/UniformReserve/Fresh/Thms.lean
