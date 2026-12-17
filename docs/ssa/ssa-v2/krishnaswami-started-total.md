# Total safety at parts with a fitting start

[**Neel Krishnaswami**](../../../NOTICES/KrishnaswamiSSA/README.md) wrote
the SSA-v2 definitions and proofs in this overlay. At
`5f8fd95005f04ba6983abaffe609391fd9468fa3` the SC hereditary closure
changes at **every recursive stage**. The
[earlier closure](krishnaswami-total-closures.md) keeps its meaning and names.

A start is a known, fitting one-thread configuration with the given part
beside some environment, possibly with more names. It says nothing about
whether the thread can take a step. At any part, the new stage requires
validity on runs. If a start exists it also requires either one total step
or replacement of a prefix under a supported continuation, using a smaller
ordinal. Without a start, exactly support of the tree by the known names
remains. A test only at the outer precondition would miss recursive calls
at parts that no run visits.

```lean
import Silmaril.SSA.KrishnaswamiStartedTotal.Thread.PoolTotClSeq.Thms

#check SSA.V5f8fd950.SC.Pool.totClO_iff
#check SSA.V5f8fd950.SC.Pool.totCl_iff_of_not_hasStart
#check SSA.V5f8fd950.SC.Pool.TotCl.hasStart
```

At `25ea548207a0332595ca5f20451eb4aef9db2073`,
`notes/lab-assertions-fork.md` §9 after item 78 explicitly records an
amendment to the interpretation of decision 76. It does **not** attribute
the amendment to a new decision by the owner. See also
`notes/concurrent/invariant-safety.md` §7.12 and
`notes/concurrent/total-runs.md` §§10.3, 10.5.
