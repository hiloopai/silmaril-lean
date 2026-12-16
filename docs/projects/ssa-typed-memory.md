# Typed concurrent SSA on whole cells

**Neel Krishnaswami** wrote *SSA v2* and *The concurrent calculus*.
The [notice](../../NOTICES/KrishnaswamiSSA/README.md) records attribution
and provenance for revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
This direct specialization and its proofs are new Silmaril work. They
leave the pinned development unchanged.

Import [Silmaril.SSA.MemoryDialects.Typed.Thms](../../Silmaril/SSA/MemoryDialects/Typed/Thms.lean).
The result is finite partial correctness for the standard heap model.
The [whole-cell dialect guide](ssa-memory-dialects.md) specifies each
machine, the ordinary race test and the UB conventions.
