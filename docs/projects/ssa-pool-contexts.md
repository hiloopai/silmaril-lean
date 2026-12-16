# Recursive contexts for concurrent SSA pools

**Neel Krishnaswami** designed the concurrent model and wrote its underlying
Lean development in *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [source and third-party notice](../../NOTICES/KrishnaswamiSSA/README.md).
The specification is in `notes/concurrent/model.md` §5.12 and
`theorems.md` §6.2 E (P4). The argument in `proofs-pools.md` (P4)
leaves the limit of successive replacements unchecked.

The typing of recursive trees and the proof for a whole pool of recursive
calls are new. The proofs adapt Krishnaswami’s one-thread argument
(`lean/SSA/Thread/PoolLoopCong` through `PoolLoopCong6`) and his proofs
in `PoolSafe`, `PoolBeside`, `PoolResume`, `PoolReplace`, `PoolSeq`,
`PoolSync`, `PoolCong` and `PoolFork`. The original pool observations,
safety predicates and types of holes are unchanged.
