# Base S2 · Which inputs expose a private name?

Neel Krishnaswami’s *ssa-v2*, [notice](../../../../NOTICES/KrishnaswamiSSA/README.md),
`80df7eaef18731316a51ccf036a32b6eb662b033`.
Compare `notes/lab-assertions.md` §§4.10, 6.1,
`notes/lab-assertions-{theory,proof}.md` §1.3 and
`lean/SSA/Ref/{Sound,Replace}.lean`.

**One successful outcome with no surviving private name suffices at
each input.** This gives syntactic weakening through replacement even
for ghost producers that require effect transfer. The criterion also
works with nested replacements. An [inline producer](inline-independence.md)
refutes unrestricted S2 under the original five contracts.

## Comparison and proof index

The note’s consequence argument handles freshness required on **entry**.
One-name replacement requires freshness at the **exit** of its producer.
Adding a variable strengthens this promise. These new proofs use
`Std.specs`, its empty axiom table and `HeapTypicality.effects`. A
[site](base-escape.md) has an exact input, a unique result and heap
per witness, and a total nonblocking producer premise.

| Claim | [Public API in `SSA.BasePreservation.Live`][api] |
| --- | --- |
| What does one successful run tell us? | [`exists_unique`, `at_name`, `realized`, `unbound_iff`][out] identify the unique outcome up to name restriction. Every fresh witness has a representative. [`count`][der] gives exactly zero or one live bound name on **every** run, even with arbitrary compatible frames. |
| When do the two exits agree on an inhabited input? | [`fiber_iff`][transport] gives an equivalence. Either the substitution retains all names visible here, or the producer has an unbound outcome. `exits_iff` tests the full input domain. `location_iff` shows that adding one location detects any live input. |
| Can the producer be retyped? | `retype` takes the ordinary transported typing. An empty frame records that the precondition admits a heap here. Exit agreement on these inputs suffices to retain totality and the **entire** effect. |
| Can a whole judgment be weakened? | [`Tracked.weaken`, `Tracked.substitute`][der] work for all four judgments. At each replacement use the run test or an existing `Standard.Producer` certificate. `Tracked.readOnly` implements the test from the read-only grade alone. `Tracked.of_covered` includes the earlier fragment. |
| What would disprove unrestricted weakening? | `obstruction` strengthens [`Escape.obstruction_of_failure`](base-escape.md). At a particular admissible input, the added variable makes another name visible and **every** run leaves one private name live. The producer cannot promise read-only behavior. |

“Live” counts bound names in the result **or** final heap, including
stored pointers. [`Unbound`][defs] permits arbitrarily many discarded
names. The criterion depends on program behavior. No assumption about
the syntax of an unbound producer or its callers is needed.
The proof uses Krishnaswami’s `AgreeReg.replace` and
`spec_unique` and Silmaril’s `VectorTypicality.live_card`.

For a genuine failure all three ordinary premises must already admit
arbitrary substitution at the obstructing site. [Embedded producers](base-total-exits.md)
are excluded. A live ghost alone is insufficient. Even if every typing
at the stronger exit fails, the [equation can have another proof](../../guides/ssa-base-structure.md#weakening-can-require-a-different-final-rule).
The theorem includes base parallel inference and makes no claim about
the threaded calculus or several witnesses.

## A collision on a disabled input

Only a left flag admits an initial heap. The producer inhales an
arbitrary address and returns the address already in scope. With a
right flag the postcondition would expose the witness. Hence the old
global collision test rejects this site, although the producer is
read-only wherever it is called. [The test][test] also excludes both
earlier syntactic certificates and every nonblocking typing without
region effect transfer. This distinguishes the **local tests**.
It does not assert that the two fragments derive different equations.

```lean
import Silmaril.SSA.BasePreservation.Live.Thms

open SSA SSA.Ref SSA.BaseStructure SSA.BasePreservation
open SSA.BasePreservation.Escape (Addr Proven Site Collision)

example :
    let s := Live.Test.site ℕ
    let σ := Subst.ofRen (Ren.wk (Γ := s.Γ) (A := Addr))
    Collision s.Q σ ∧ ¬ Live.Exposes s σ ∧ ¬ Standard.Producer s.Q s.c s.P ∧
      Proven (wk Addr s.equation) :=
  ⟨Live.Test.clash, Live.Test.producer.2.avoids _, Live.Test.no_certificate,
    Live.Test.equation.weaken Addr⟩

-- No restriction on caller code or on the added sort.
example (s : Site ℕ) (A : SSA.Std.sig.Ty) (hr : s.ε₀.ro)
    (hc : Live.Tracked s.produce) (hl : Live.Tracked s.left) (hu : Live.Tracked s.right) :
    Proven (wk A s.equation) :=
  (Live.Tracked.readOnly s hr hc hl hu).weaken A

#check Live.fiber_iff
#check Live.count
#check Live.obstruction
```

```sh
mod=Silmaril.SSA.BasePreservation.Live.Thms
lake build --wfail +$mod
lake env leanchecker --fresh $mod
```

[api]: ../../../../Silmaril/SSA/BasePreservation/Live/Thms.lean
[defs]: ../../../../Silmaril/SSA/BasePreservation/Live/Defs.lean
[out]: ../../../../Silmaril/Proofs/SSA/BasePreservation/Live/Outcomes.lean
[transport]: ../../../../Silmaril/Proofs/SSA/BasePreservation/Live/Transport.lean
[der]: ../../../../Silmaril/Proofs/SSA/BasePreservation/Live/Derivations.lean
[test]: ../../../../Silmaril/Proofs/SSA/BasePreservation/Live/Test.lean
