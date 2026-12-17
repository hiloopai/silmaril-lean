# Can outer loop uniformity forget a private name?

**No in general, even for a local SC machine satisfying progress.**
A pure map can discard a name that is absent from the parent's owned
part. Two projected rounds then agree at every entry, but only the
loop that remembers the name can sustain infinitely many marked moves.
The name-preserving rule remains sound.

**Neel Krishnaswami**, [*ssa-v2*][notice],
`notes/concurrent/equations.md` §4.6 and
`notes/concurrent/refinement.md` §§4.3, 4.12–4.13 at
`2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`.
His [outer rule][rule], [uniformity field][field] and [run order R0][r0]
are the objects tested here. The new proofs adapt Silmaril's
[local counterexample][old] and [history construction][history].
The blocked base instruction is gone. The child now diverges by
silent feedback in the [designated syntax][terms].

The [history example on valid runs](history-uniformity.md) also
refutes both five-test uniformity laws and shows how a fresh
substitute for a private name can lose compatibility with a frame.

## What is proved?

All names below are in `SSA.Refinement.Uniform`.

| Question | Checked result |
| --- | --- |
| Is a pure change of state enough? | [`Labels.notUnif`][labels] refutes the released four-test obligation. `pureErase`, `validExit`, `validSource`, `validTarget`, `validErase` and `roundEq` give the semantic premises on closed labels. Both feedback terms are valid, but `feedbackNe` separates them. |
| Does adding joint deadlock repair the implication? | `Labels.roundRuns` holds for every satisfying input and admissible name set. `Labels.feedbackNotLeRet` refutes even the forward R0 order at one such input. [`square` and `notLeS`][loops] also test the no-fault order. |
| Which observation fails? | [`linkedInfs` and `rankedNoInfs`][obs] separate one named observer. `everyCheckpoint` proves that **each** finite checkpoint is reachable on both sides. [`finiteAgreement`, `divAtAgreement`, `deadForward` and `reverseRuns`][loops] account for the other tests at all supported entries. |
| Which maps are safe to use? | Krishnaswami's [`pool_unifN`][unifn] proves the name-preserving rule. [`bounded_iff`][fiber] characterizes its guard. `designated_finite` and `interpreted_finite` supply the corresponding `UnifOn` fields from `UnifN`. |

## Why one round matches

The parent owns an exclusive counter. Each allocation adds a fresh
history entry. A fork transfers that entry to the child. The parent
retains the counter and a handle with a name-free postcondition.
The original loop passes the last key to its next allocation. The
other passes unit. Either allocation may choose a well-founded rank.
Only the first can also link to its predecessor.

After projecting a single round, the fresh key is private. For any
one witnessing run, the ranks appearing in it form a countable set.
One branching rank can accommodate them all as children. Substituting
that rank for a link preserves the run's observations. The choice of
rank can depend on the run. In the full loop the observer checks a
longer prefix at every mark. Consecutive links can continue forever.
Ranked entries would have to descend indefinitely in a **single** run.

The [machine proofs][model] check W1, equivariance, locality, no
invention of names, precision and I0, including ghost operations.
I0 excludes defined empty response sets. It permits faults off the
invariant and divergent computations. No scheduling fairness is assumed.

## Applying the repair

Hold the image and the owned part fixed and consider all source states
in the invariant with that image and part. Suppose their names fit in
a finite set. If the invariant and map are supported by the parameters,
a name outside the parameters, image and part could be swapped for a
fresh name outside that finite set, with the same image and part.
This proves `KeepsNames`. Finitely many states in each such fiber
suffice, without injectivity or a uniform bound on fiber size.

The equivalence characterizes the **guard**. Other maps may also be sound.
The negative result concerns semantic preservation on general SC
models. It gives neither a derivation of the premise from a fixed
syntactic axiom set nor a counterexample on the standard heap.
See [uniformity on the standard heap](uniform-derivations.md) for the
finite and infinite tests, elimination with a source variant, and
non-derivability of the history square at the inner flag.
See [outer determinacy](outer-equations.md) for that heap's soundness
theorem excluding unrestricted outer uniformity.

## Reproduce

Save the client below as `Client.lean` and run from the project root.

```sh
m=Silmaril.SSA.Refinement.Uniform.Labels.Thms
make check CHECK_TARGETS="+$m"
lake env lean -DwarningAsError=true Client.lean
lake env leanchecker --fresh "$m"
```

```lean
module
import Silmaril.SSA.Refinement.Uniform.Labels.Thms

namespace SSA.Refinement.Uniform
open Pool
open scoped PoolTraces.Uniformity

example : ¬ Labels.equality.Unif ∧ Labels.equality.UnifN :=
  ⟨Labels.notUnif, Labels.unifN⟩

example : Labels.equality.UnifOn (fun _ J τ => FiniteFibers J τ) :=
  Labels.unifFinite

example : ∀ a w, machine.step a w ≠ some ∅ := progress

example {D : Finset ℤ} {x : ℤ} {p : Share} (hx : x ∈ D)
    (h : (x, p) ∈ Machine.namesPost (entries ℤ) D) :
    EquivRet machine sem D (projected x) (ranked ()) p :=
  squareRuns hx h

example : LeRet machine sem {0} (Tree.dagger ranked ()) (Tree.dagger linked 0) initial ∧
    ¬ LeRet machine sem {0} (Tree.dagger linked 0) (Tree.dagger ranked ()) initial :=
  ⟨reverseRuns (Finset.mem_singleton_self _) initialEntry, notLeRet⟩

example : (∀ n, Covers machine sem observer {0} (start (Tree.dagger ranked ())) 0 n) ∧
    ¬ Infs machine sem observer {0} (start (Tree.dagger ranked ())) 0 :=
  ⟨fun n => (everyCheckpoint n).2, rankedNoInfs⟩
end SSA.Refinement.Uniform
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[rule]: ../../../../Silmaril/SSA/KrishnaswamiDesignations/Conc/Rules/Thms.lean#L578
[field]: ../../../../Silmaril/SSA/KrishnaswamiDesignations/Conc/EqUnif/Defs.lean
[r0]: ../../../../Silmaril/SSA/KrishnaswamiRunSafety/Thread/PoolLeR/Defs.lean
[unifn]: ../../../../Silmaril/SSA/KrishnaswamiDesignations/Thread/PoolUnifEq/Thms.lean
[old]: ../../guides/ssa-local-pool-uniformity.md
[history]: ../../guides/ssa-pool-uniformity.md
[terms]: ../../../../Silmaril/SSA/Refinement/Uniform/Labels/Defs.lean
[labels]: ../../../../Silmaril/SSA/Refinement/Uniform/Labels/Thms.lean
[obs]: ../../../../Silmaril/SSA/Refinement/Uniform/Observer/Thms.lean
[loops]: ../../../../Silmaril/SSA/Refinement/Uniform/Loop/Thms.lean
[model]: ../../../../Silmaril/SSA/Refinement/Uniform/Model/Thms.lean
[fiber]: ../../../../Silmaril/SSA/Refinement/Uniform/Fiber/Thms.lean
