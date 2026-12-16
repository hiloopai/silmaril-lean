# Base S7 and S2 · Total typing at a new exit

Neel Krishnaswami’s *ssa-v2*, [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md),
`80df7eaef18731316a51ccf036a32b6eb662b033`.
Compare `notes/lab-assertions.md` §§4.10, 6.1 and
`notes/lab-assertions-theory.md` §§1.3, 1.6, 1.8, 8.3.

**Contextual stoup β preserves typing in both directions for embedded
λ_lab**, even in total mode with active read-only invariance. The new
proofs use the original five heap contracts, empty axiom table and
`HeapTypicality.effects`. They restrict the **program** to ordinary
sequential code. Every rule is available in the starting derivation.

| Claim | [Public API in `SSA.BasePreservation.Tightening`][api] |
| --- | --- |
| S7, left to right | `contract_reg`, `contract_lab` preserve mode, exit, all entry assertions and effects. They also give the equation. Includes value and stoup β, projections, total fix unfolding and changes in subterms via [`Contract`][contract]. |
| S7, right to left for stoup β | `expand_reg`, `expand_lab` have the same guarantees for [`Extract`][extract], including multiple uses and disjoint expansions under binders. Supply only the expanded program as an embedding. |
| S2, unrestricted proof of an embedded replacement producer | `producer` gives a certificate from **any** total typing at the one-name exit. `Standard.producer_exit` then gives a nonblocking proof of the stronger exit after **any** substitution for an exact input. The witness may escape. |
| S2, arbitrary judgment | `obstruction` excludes every embedded producer at the failing site of [`Escape.obstruction_of_failure`](base-escape.md). Unrestricted S2 with the original contracts remains open. |

## Why a partial check can retain totality

For the **same embedded term**, `combine_reg` and `combine_lab` take
the mode from one typing and the exit and exact effects from a partial
typing. The second input must imply the first. Label entries compare
pointwise on heaps. The first effect algebra can be arbitrary.

1. [Intersect][both] the exits of a regular proof and a
   [backward check](../../ssa-sequential-exits.md). The label `meet`
   rule unions acceptable entries. Intersection requires a different
   construction. [`agree_split`][action] identifies the residual heap
   and specification parameter of both checks. An extra existential
   parameter carries freshness exclusions through allocation.
2. For [total loops][loops] intersect the old variant-indexed invariant
   with the partial backward invariant, which is independent of the
   variant. Keep the same well-founded relation without requiring it
   to be transitive.
3. At [`roInv`][normal] the original conclusion supplies the backward
   check. The premise supplies the mode beside the same frame.
   `regular_reg` and `regular_lab` thus erase the region or entry
   grades and remove `roInv`, both effect-transfer rules and `replace`.
   `tighten_reg` and `tighten_lab` do this at any exit passing
   `Admits`. No equation alone confers totality.
4. [Apply][results] regular β, recover the equation by sequential
   `lift_heap` and transfer the original grade. For S2, nonblocking
   reconstruction on heap code gives the certificate instead.

The [active ghost counterexample](base-invariant.md) still refutes
unrestricted stoup expansion. The reverse theorem here concerns
**stoup** expansion. It does not classify all reverse value or fix
rules. Neither theorem rewrites the threads of `par`. For weakening,
[`Covered`](base-escape.md) permits whole derivations with parallel
rules and arbitrary caller continuations. The producer theorem alone
does not transport those two caller typings.

## Public client

```lean
import Silmaril.SSA.BasePreservation.Tightening.Thms

open SSA SSA.Ref SSA.Std SSA.Conservativity.Sequential
open SSA.BasePreservation SSA.BasePreservation.Escape
open SSA.BaseStructure (wk)

-- The substituted jump uses an active invariant. Keep the exact
-- stoup and all effects when reintroducing an identity binding.
example (G : Assn (model ℕ) []) :
    let t : Reg sig [] (.arr .unit) := .app .stoup .unit
    let L : LTyR (model ℕ) [] (.arr .unit) := .arr .unit .top .one
    let X := ((L.and G).star .emp).seq .one
    let P := (Assn.top.and G).star .emp
    Proven (.reg .tot X (embed (model ℕ) (.slet .stoup t)) P (Fx.one.both .one)) := by
  intro t L X P
  have jump : Proven (.reg .tot L (embed (model ℕ) t) .top Fx.one) :=
    .app .stoup .unit (Fx.le_refl _)
  have h := jump.roInv trivial G .emp Fx.one
  exact (Tightening.expand_reg (ν := .part) (u := .slet .stoup t)
    (.bind .stoup (embed (model ℕ) t) rfl) h).1

-- An arbitrary location can be added even if the produced name escapes.
example (s : Site ℕ) (w : Reg sig s.Γ (.arr s.A)) (h : s.c = embed (model ℕ) w)
    (d : Proven s.produce) (dl : Covered s.left) (dr : Covered s.right) :
    Proven (wk Addr s.equation) := by
  rw [Site.produce, h] at d
  exact (Covered.certified s (h.symm ▸ Tightening.producer d) dl dr).weaken Addr

#check Tightening.combine_lab
#check Tightening.contract_lab
#check Tightening.obstruction
```

```sh
mod=Silmaril.SSA.BasePreservation.Tightening.Thms
lake build --wfail +$mod
lake env leanchecker --fresh $mod
```

[api]: ../../../../../Silmaril/SSA/BasePreservation/Tightening/Thms.lean
[contract]: ../../../../../Silmaril/SSA/BasePreservation/Context/Defs.lean
[extract]: ../../../../../Silmaril/SSA/BasePreservation/Expansion/Defs.lean
[both]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/Tightening/Combine.lean
[action]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/Tightening/Actions.lean
[loops]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/Tightening/Loops.lean
[normal]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/Tightening/Regular.lean
[results]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/Tightening/Consequences.lean
