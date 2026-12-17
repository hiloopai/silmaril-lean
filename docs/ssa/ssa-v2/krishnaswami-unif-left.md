# When a loop thread leaves the pool

[**Neel Krishnaswami**](../../../NOTICES/KrishnaswamiSSA/README.md)
establishes (F0) in *ssa-v2*, revision
`1eb1e67f1527e94652b69e5cc936b85c4a3e0011`.
If a finite prefix reaches a state without the principal thread and
infinitely many marked moves are possible from there, the mapped
loop also admits infinitely many marked moves. This direction needs
the body comparison on runs but no `KeepsNames` premise.

See [the header](../../../Silmaril/SSA/KrishnaswamiUnifLeft/Thread/PoolUnifLeft/Thms.lean),
[all 12 source names](unif-left-names.tsv) and the
[six changed source files](delta-unif-left.tsv).
