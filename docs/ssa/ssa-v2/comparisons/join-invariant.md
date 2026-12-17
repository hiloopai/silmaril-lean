# Why a read-only pool can lose an invariant at a join

[Neel Krishnaswami][notice] asks in *ssa-v2* whether the observations of
a **whole unit of threads** can justify the read-only invariant rule
(`notes/concurrent/hiding.md` §2, N5 at
`e2daad67e2a247d5555905693012233c69055588`). The answer is **no**.
The [Silmaril proofs][api] check his example, including the discarded
heap read and the choice of transfer formula after erasure.

## The two obligations

Start with one cell `l ↦ 0` and no tokens. Give the cell to a child, let
the child stop immediately, join it, read the cell and return unit. Let
`Q(l)` mean either `l ↦ 0` or `l ↦ 1`, with no tokens.

| Question | Checked answer |
| --- | --- |
| What can an observer distinguish? | `observations` gives pool equivalence to returning unit from the initial part. The fork–join law removes the immediate child, and the ordinary owned read has the same observations when its reply is ignored. Hence `read_only` proves `Pool.RoU`. |
| Which exit assertions are safe? | `safe` proves annotated safety if the post admits both parts in `Q(l)`. With the address known, `safe_iff` gives exactly this condition for partial safety of the erased tree. |
| Can the post additionally require `l ↦ 0`? | `not_annotated` and `not_invariant` refute the strengthened safety clause. The latter allows arbitrary levels, obligations and mode. |

A run gets the actual deposit back. A safety proof at a join must continue
from **every** part that the handle formula permits. The alternative
`l ↦ 1` is such an obligation. The example does not claim a run that
writes 1.

## Why erasing the annotation does not help here

The [model][defs] uses standard heaps and heap actions. To respect
renaming, the formula language has one `Q` **per address**. Each is
precise because a subheap of a given whole has at most one value at a
given key. The child stops with a subpart of the single initial cell.
This forces the address of the formula, the child's part and the empty
remainder. The handle fixes the same formula at the join.
`necessary` rules out every alternative safety proof in this model.

A richer language could offer a formula for exactly `l ↦ 0`. This
example uses a restricted formula language and checks a semantic
implication. It leaves the existing segment-based rule and its
restriction on effect transfer through thread laws intact.

See [run posts and N5 with standard heap formulas](outbox.md) for the
exact return and safety conditions with `l ↦ −` and the effect of
choosing `l ↦ 0` as the transfer formula.

The [typed total-mode counterexample](total-invariant-on-runs.md)
uses the standard heap with no read. It also separates the two
equation flags of the revised calculus.

## Public client

Build with `lake --wfail build +Silmaril.SSA.JoinInvariant.Thms`.
Save the example as `Client.lean` and run `lake env lean Client.lean`.

```lean
import Silmaril.SSA.JoinInvariant.Thms

open SSA SSA.JoinInvariant
open scoped SSA.ProdAlg

example (l : ℕ) :
    Pool.RoU (SSA.Std.modelD16 ℕ).Mt sem (fun _ => ∅) {l}
      (exampleTree l) (part l 0) ∧
    (SSA.Std.modelD16 ℕ).Mt.SafeDRev sem (fun _ => {x | x.2 ∈ sem l})
      (fun _ => ∅) {l} (exampleTree l) (part l 0) ∧
    ¬ (SSA.Std.modelD16 ℕ).Mt.SafeDRev sem
      (fun _ => {x | x.2 ∈ sem l ∧ x.2 = part l 0})
      (fun _ => ∅) {l} (exampleTree l) (part l 0) :=
  ⟨read_only (by simp), safe (by simp) (Set.Subset.refl _), not_annotated⟩

#check SSA.JoinInvariant.safe_iff
#check SSA.JoinInvariant.not_invariant
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[defs]: ../../../../Silmaril/SSA/JoinInvariant/Defs.lean
[api]: ../../../../Silmaril/SSA/JoinInvariant/Thms.lean
