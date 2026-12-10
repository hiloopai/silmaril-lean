# Divergence-sensitive assessment of LetParIter generators

The raw Brookes observers compare completed open words and results,
productive families of literal visible prefixes, and a visible prefix
followed by an infinite silent tail. A silent dispatch contributes no
letter to a prefix. An infinite succession of dispatches can still be a
silent tail. Both infinite observers use raw, store-contiguous executions.
[Observation definitions][observations]

## Constructor inventory

The table covers all 29 constructors of the proof-relevant
[LetParIter.Equiv relation][equations]. A checked instance applies to the
specified derivations and their direct machine presentations.

| Constructors | Status for divergence-sensitive observations |
| --- | --- |
| `refl`, `symm`, `trans` | Structural properties of mutual observation inclusion at the machine level. |
| `native` | Open. The imported typed LetIter equations require a separate assessment. |
| `rename`, `bsubst` | Open for typed renaming and simultaneous pure bound substitution. |
| `op`, `let₁`, `pair`, `let₂`, `inl`, `inr`, `case`, `abort`, `iter` | Open for these typed congruence constructors. |
| `par` | Parallel-context refinement composes at the machine level. The writer instance below checks one use of this typed constructor. A general typed result is open. |
| `swap`, `assoc`, `unitLeft`, `unitRight`, `letEta` | Mutual ranked weak simulations on the exact canonical machines for all typed derivations and environments. [Structural law theorems][structural-laws] |
| `purePair`, `map`, `parCaseLeft`, `parCaseRight` | Open for the exact typed generators. |
| `letBeta` | Open for the exact typed generator. |
| `iterFixpoint` | One checked isolated typed instance and the same instance in a typed parallel writer context, described below. The general generator is open. |
| `iterUniformity`, `iterBind` | Open for the exact typed generators. |

The actual generated-equation counterexample category is empty in this
assessment. The generic Boolean-store example from #5695 refutes closure
of mutual isolated machine observation inclusion under parallel. It has
no `LetParIter.Equiv` witness. The subsequent [canonical lowering audit][audit]
checks the purity and completed-projection boundaries and the closed native
`unitEta` case. [Context analysis][contexts]

## Typed fixpoint instance

The seed loads a word and writes back the word it read. Each body
invocation acquires and releases the mutex with thread `false`, then
returns the continue summand. The peer writes its bound input word,
then releases the mutex with thread `true`. The generated `iterFixpoint`
proof connects the exact iteration derivation and the `let₁`/`case`
unfolding. The generated `par` proof uses that equation and reflexivity
on the writer. The two machines have independent finite projection
proofs to the corresponding SC denotations, both in isolation and with
the peer. [Derivations and projections][fixpoint]

The unfolded machine tracks the first body separately. The case always
selects the continue branch. Its silent dispatch enters feedback using
the bound variable as the inner seed value. The folded machine makes the
same silent dispatch from the first body's result. Forgetting the
first-invocation marker preserves every labelled step. Conversely every
folded step lifts from the current unfolded control, including when the
writer takes the step. Whole runs therefore preserve the store and label
sequences, with every raw prefix and any silent tail intact. Mutual
inclusion covers all three observations for these presentations in
isolation and in this writer context. [Observation comparison][comparison]

A held mutex disables the acquire. The checked productive schedule from
a held mutex runs the seed, then the writer's store and release, then
the loop. A second checked schedule starts with a free mutex and leaves
the enabled writer at its entry forever. Its raw word starts with the
two visible seed accesses and the first acquire. From the same free store,
a schedule can start with the writer's write edge. The phase marker allows
all these schedules on both endpoints. This is the obstacle to using this
instance as a counterexample. The scope is the direct case dispatch for
a body whose syntax always constructs the continue summand. Transport
of this positive comparison to canonical `lower` from #5727 remains open,
as does a general quotient result for `LetParIter.Equiv` under these raw
observations.
[Schedule witnesses][schedules] · [Canonical lowering][5727]

## Dependencies and checks

- [#5666][5666] landed at `217551de072a2cc21c8b36815472bbea18949da8` with head `58f42f79dcfa81afee309a386cfad633a7be7310` and supplies the raw observations.
- [#5681][5681] landed at `2cbcb1e68c9d43e9fdf9ab6a5d8847f7854d5c63` with head `d8ff8609992a66aff764d80ea7ef26ec320710db` and supplies the typed parallel finite projection and machine scheduler results.
- [#5695][5695] landed at `249164fce572bc2f84a4e5377f1ca91160b0d019` with head `3e4e1291a3dac677e8e37ac86e722feef85b6212` and supplies the parallel-context comparison boundary.
- [#5700][5700] landed at `6fad066a28bb37d70f702aa43d490ba373ae6362` with head `7353b8216d1cc9d59c9b09d06d895bba40cf773a` and supplies the machine composition, typed iteration bridge, and one isolated `letEta` instance.

```sh
make check CHECK_TARGETS='+Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Generators.Axioms'
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/BrookesLetParIterGenerators.lean
```

[structural-laws]: ../../../Silmaril/SSA/Isotope/BrookesLetParIter/Divergence/StructuralLaws/Thms.lean
[equations]: ../../../Silmaril/SSA/Isotope/LetParIter/Equations/Defs.lean
[observations]: ../../../Silmaril/Semantics/Brookes/Divergence/Defs.lean
[contexts]: brookes-parallel-contexts.md
[fixpoint]: ../../../Silmaril/Proofs/SSA/Isotope/BrookesLetParIter/Divergence/Generators/Fixpoint.lean
[comparison]: ../../../Silmaril/Proofs/SSA/Isotope/BrookesLetParIter/Divergence/Generators/Observations.lean
[schedules]: ../../../Silmaril/Proofs/SSA/Isotope/BrookesLetParIter/Divergence/Generators/Schedules.lean
[5666]: https://github.com/hiloopai/silmaril-lean/pull/5666
[5681]: https://github.com/hiloopai/silmaril-lean/pull/5681
[5695]: https://github.com/hiloopai/silmaril-lean/pull/5695
[5700]: https://github.com/hiloopai/silmaril-lean/pull/5700
[5727]: https://github.com/hiloopai/silmaril-lean/pull/5727
[audit]: brookes-letpariter-obstruction.md
