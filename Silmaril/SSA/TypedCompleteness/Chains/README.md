# Neel Krishnaswami’s SSA — exact typing of allocation chains

**Neel Krishnaswami** wrote *ssa-v2*, the sequential assertion rules
and the C2 conjecture in `notes/lab-assertions.md` §6.4. See the
[permission and attribution notice](../../../../NOTICES/KrishnaswamiSSA/README.md)
for revision `80df7eaef18731316a51ccf036a32b6eb662b033`. These are new
Silmaril proofs. The original port and its region axiom table are unchanged.

## Result

For a direct sequence of any number of allocations followed by a pure
jump, the following are equivalent at the **same** input and exits.

1. The original table derives a partial typing at the unconstrained grade.
2. It derives the self-equation.
3. There is a number `k` such that every admitted owned input passes
   the following test. At each allocation choose at most `k` exceptional
   addresses. For **every** other address at which the new cell joins the
   heap, the rest of the sequence must pass. At the jump, check the
   specified post on the final heap and returned value.

The bound is uniform. The exceptional set can depend on the entire heap,
parameters and all previous choices. The test imposes no bound on
input size. Initializers may use previously allocated addresses. All
new cells persist. A partial typing also suffices for a total one.
With identity exit effect, the total typing certifies determinism and
nonblocking. Other exit effects must be accounted for in the region grade.

## API and correspondence

Import [`Chains.Thms`](Thms.lean) and open `SSA.TypedCompleteness.Chains`.
The standard name type is infinite with decidable equality.

| Source in *ssa-v2* | New declarations | Scope |
| --- | --- | --- |
| `lean/SSA/Ref/Sound.lean` | `necessary`, `necessary_eq` | Any sequential effect algebra on `Std.model`. In an equation only the tested endpoint need be a chain. |
| `lean/SSA/Std/Specs.lean`, `Ref/Assn.lean` | `total`, `typing_iff`, `self_iff` | The original `Std.specs` and `HeapTypicality.effects`. |
| `lean/SSA/Std/Model.lean`, `Model/Heap.lean` | `of_support` | Semantic safety implies the test at any bound covering the number of names in the environment or heap support outside the domain. |
| `lean/SSA/Ref/Ren.lean` | `chain_ren`, `pass_ren` | Rename a chain and project the environment. |

The [invariant](../../../Proofs/SSA/TypedCompleteness/Chains/Invariant.lean)
extends [the single-allocation bound](../../AllocationFreshness/README.md).
An action step takes the larger of the context support bound and the bound
for the rest of the chain. Framing reassociates joins. Read-only invariance
cannot apply on an inhabited input when the domain grows. The induction
allows arbitrary intermediate syntax and rules, including replacement,
loops, ghost code and effect transfer. For sufficiency, [a fixed ghost
sort](../../../Proofs/SSA/TypedCompleteness/Chains/Guard.lean) names each
exception set at the step where it is needed.

The [general sequential S8 result](../../../../docs/projects/compilers/ssa-sequential-exits.md)
characterizes partial typings by a backwards calculation at a ghost sort.
The chain test gives a numerical criterion and also covers totality and
equations. It measures the proof obligations of the action rules. The
machine still chooses names outside the support of the entire heap.
Semantic safety alone can fail to give a uniform bound with unbounded
dangling pointers. The self-equation criterion does not decide equality
of different programs.

## Reproduce

```sh
lake build --wfail +Silmaril.SSA.TypedCompleteness.Chains.Thms
make check CHECK_TARGETS='+Silmaril.SSA.TypedCompleteness.Chains.Thms'
```

Save as `ChainsClient.lean` and run
`lake env lean -DautoImplicit=false -DwarningAsError=true ChainsClient.lean`.

```lean
module
import Silmaril.SSA.TypedCompleteness.Chains.Thms

open SSA SSA.Ref SSA.Std SSA.HeapTypicality SSA.TypedCompleteness.Chains

-- The second cell points to the first. Keep both cells and return the second.
def linked {Γ : Ctx sig} : RTm (model ℕ) Γ (.arr (.base .loc)) .reg :=
  .op .alloc (.pop (S := sig) (.num 7) .unit)
    (.op .alloc (.pop (S := sig) .ptr (.var .z)) (.app .stoup (.var .z)))

-- An equation to *any* other region suffices for total typing of this endpoint.
example {Γ : Ctx sig} (P : Assn (model ℕ) Γ) (U : Assn (model ℕ) (.base .loc :: Γ))
    (s : RTm (model ℕ) Γ (.arr (.base .loc)) .reg)
    (eq : Der (specs ℕ) (effects ℕ) (.eqReg (.arr _ U .one) linked s P)) :
    Der (specs ℕ) (effects ℕ) (.reg .tot (.arr _ U .one) linked P Fx.detNb) := by
  have hc : Chain (linked (Γ := Γ)) := .alloc _ (.alloc _ (.ret _))
  exact total hc (necessary_eq hc eq) (Fx.le_refl _) (Fx.one_le _)

#print axioms SSA.TypedCompleteness.Chains.self_iff
#print axioms SSA.TypedCompleteness.Chains.of_support
```
