# One deterministic witness for a composite SC thread

**Neel Krishnaswami** proposes closing determinacy under refinement,
sequencing and loops in *ssa-v2*, `notes/concurrent/invariant-safety.md`
§7.13 (F), revision `4bbdd91b34c43309239c59e0f09b17ada8e66c20`.
**On the standard SC heap this closure is equivalent to his original
single-witness predicate.** The equivalence holds for every nominal
result type, thread tree, part and public reservation, including the
empty reservation. It requires no termination premise.

Use [`SSA.RunEffects.DetClosure.standard_iff`][api]. Its forward
direction gives a finite set of extra names `s` and a deterministic
base tree `b` for the initial heap `p.1`. The enlarged reservation
`D ∪ s` supports `b`. At that reservation the thread refines the
lift `b.thrF`. The reverse direction is the first constructor of
the closure.

## What is closed

Krishnaswami's [`SSA.Pool.DetR`][single] still denotes one such
witness. Silmaril's [`SSA.RunEffects.DetClosure.DetR`][defs] is
inductive over **all** nominal result types. This lets an intermediate
result or a feedback state have a different type from the final result.
In each clause the bounding computation may use a private reservation
`K ⊇ D`.

| Clause | Bounding computation and premises |
| --- | --- |
| `thr` | A single deterministic base-tree witness, including its own finite enlargement. |
| `seq` | A prefix `v` valid for `Mid` with empty stop post, followed by a family `k` supported by `sd ⊆ K`. The prefix has the predicate at `K`. At every `L ⊇ K`, each `(z,r) ∈ Mid L` with `Tree.ret z` supported by `L` and `supp r ⊆ L` must give the predicate for `k z` at `r`. |
| `loop` | A body `b` supported by `sd ⊆ K`, a growing invariant `J` and an entry `(a,p) ∈ J K`. At every supported invariant entry above `sd`, the body has the predicate and is valid for unrestricted exits, feedback into `J` and empty stop post. |

Each composite clause includes `Pool.LeRet` from the given tree to
the **whole** bind or loop at `K`. This order already includes validity
of both trees on runs with empty stop post. The feedback tests above
use the supported entries of Krishnaswami's `DetLoop`. The prose in
(F) asks for the body at every invariant entry. Such a premise gives
the supported tests immediately. The theorem thus covers that reading
too. It does not assume that `K` supports the initial return.

## Leastness and the standard bridge

The [generic header][basic] works at an arbitrary machine. `Closed`
specifies inclusion of single witnesses, downward closure under a
comparison at an enlarged reservation, and closure under valid bind
and loop. `closed` proves those laws for the inductive predicate.
In particular, `closed.bind` and `closed.dagger` use the validity
of the composite to compare it with itself. `least` maps each
derivation into any family satisfying the laws, by induction. Neither
the definition nor this induction chooses a uniform family of base
witnesses for the continuation.

At a model with Krishnaswami's `SSA.SC.DetSeq` and `SSA.SC.DetLoop`,
[`single_closed`][proof] proves the laws for the original witness
predicate. Two reservation changes are important.

- For bind, increase `K` to `K ∪ supp p`. The order gives composite
  validity, but need not bound the part's names. The original
  sequencing law can ask for a continuation at `L` when the result
  belongs to `Mid U` for some `U ⊇ L`. Extend support to `U`, use
  the induction hypothesis there, and forget back to `L`.
  **No monotonicity of `Mid` is needed.**
- For a loop, increase `K` to `K ∪ supp a`. Monotonicity preserves
  membership in `J`, and this larger set supports `Tree.ret a`.
  Apply the original loop law and forget the extra names.

In both cases, refine the witness at `K` and forget back to `D`.
The [model theorem][api] `iff_single` takes just the two laws.
[`DetSeq.standard`](deterministic-sequencing.md) and
[`DetLoop.standard`](deterministic-loops.md) discharge them on
the standard SC heap.

The [client][client] proves that the empty reservation does **not**
support a named initial return. The loop discards that name on the
first round and exits on the second. Starting with a deterministic
prefix that returns a name, the client derives composite validity,
builds a closure derivation and extracts the single witness.

## Limits and checks

At this pin (F) is a proposal on paper, lines 2421–2444.
The [definitions][defs], [leastness proof][induction], model bridge
and client are independent Silmaril work dated 17 December 2026.
The [author notice][credit] covers the reused SSA definitions and
proofs. The SHA-256 of the cited note is
`4fc4b04bc4fc8147691789c72f168dde6e80d8f3070d796ecae763f2976aca6f`.

Krishnaswami subsequently formalizes (F) at
`4b3f8f5b7262073b5b7288ca9a6c4dc4423496b1`, in
`lean/SSA/SC/Thread/EffR.lean`. His sequencing clause asks about
membership in `Mid` at any larger reservation. His loop clause requires
support for the initial return at the private reservation. This import
keeps the independent formulation described above.
The [versioned Thread import](krishnaswami-det-runs-thread.md) proves the two
inductive formulations equivalent at every machine by `DetR.iff_closure`.

This result gives no unconditional collapse for arbitrary machines.
It does not prove the separate reverse-refinement rule
`DetSoundOrder` (§7.13 (m5)) or change the predicate used in any
earlier typing or effect judgment.

```lean
module
import Silmaril.SSA.RunEffects.DetClosure.Thms

#check SSA.RunEffects.DetClosure.closed
#check SSA.RunEffects.DetClosure.least
#check SSA.RunEffects.DetClosure.iff_single
#check SSA.RunEffects.DetClosure.standard_iff
```

Run from the repository root with the pinned toolchain.

```sh
m=Silmaril.SSA.RunEffects.DetClosure.Thms
make check CHECK_TARGETS="+$m"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/run-effects/DetClosure.lean
lake env lean -DautoImplicit=false -DwarningAsError=true --run tests/ssa/run-effects/DetClosureAudit.lean
lake env leanchecker --fresh "$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

[api]: ../../../Silmaril/SSA/RunEffects/DetClosure/Thms.lean
[defs]: ../../../Silmaril/SSA/RunEffects/DetClosure/Defs.lean
[basic]: ../../../Silmaril/SSA/RunEffects/DetClosure/Basic/Thms.lean
[induction]: ../../../Silmaril/Proofs/SSA/RunEffects/DetClosure/Basic.lean
[proof]: ../../../Silmaril/Proofs/SSA/RunEffects/DetClosure/Model.lean
[single]: ../../../Silmaril/SSA/KrishnaswamiRunEffects/Thread/EffR/Defs.lean
[client]: ../../../tests/ssa/run-effects/DetClosure.lean
[credit]: ../../../NOTICES/KrishnaswamiSSA/README.md
