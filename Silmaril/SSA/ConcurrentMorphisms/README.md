# When can several instructions implement one atomic action?

**Neel Krishnaswami** designed the calculus, the model of interference and
the sequential theory morphisms in *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[authorship and provenance notice](../../../NOTICES/KrishnaswamiSSA/README.md).
The step rules, proofs about the atomic pullback and split addition are new
Silmaril work. The negative example extends Krishnaswami’s token machine.

Equality of outcomes in every fixed frame is insufficient. Another thread
may acquire a resource that is free only between two implementation steps.
A sufficient test is to replay its moves while the specification waits to
perform its action, or after the specification has performed the action.
The choice can depend on the implementation step.

Import [`Silmaril.SSA.ConcurrentMorphisms.Thms`](Thms.lean). Names below
are in `SSA.ConcurrentMorphisms` unless qualified.

## A test using only primitive transitions

Suppose a path starts with owned part `h`, returns `x` and finishes with
part `u`. The partner owns a frame `g`. Krishnaswami’s `Join h g w`
says these parts compose to the whole state `w`.

1. For each instruction prove `Updates M a h y t` at its current part.
   For **every** compatible `g` the raw step must have the singleton
   outcome `ν∅.(y, t · g)`. The result and change of the owned part
   are independent of the frame. In particular the step cannot block.
2. Compose with `Path.more` and `Path.last`. The known names `s`
   cover each pre-step part and support each continuation. The next
   instruction can use the previous return. At a proper prefix either
   prove `Room t h` (every frame fitting the next part fits the previous
   one), or prove that `s` contains the names of the final part `u`.
3. To compare with an existing atomic instruction `b`, show
   `Updates N b h x u` at the **initial** part. `Path.atomic` gives
   reductions in both directions. For the atomic pullback of the code,
   this last check follows from `Path.pull_updates`.

Why does the alternative in step 2 work? Each transition preserves the
compatibility of every old frame (`Updates.room`). If the intermediate
part admits more frames, all of them will still fit the final part
(`Path.room` on the suffix). Once its names are known the atomic side
can step early and wait there. In the reverse comparison the implementation
can run its prefix in the current frame and match the atomic step at the
last instruction.

| Goal | Public result |
| --- | --- |
| Compute the fixed-frame outcome and rule out faults, divergence and blocking | [`Path.collapse`, `Path.tripleTotal`](Uniform/Thms.lean) |
| Compare a body with its atomic meaning in every environment | [`Path.pull_iff`](Uniform/Thms.lean) |
| Use a native implementation body `F.code` and the model reduct with the scheduler kept | [`reduct_action_iff`](Thms.lean) |
| Substitute for a family of primitives in one runtime | [`Splits.total`, `Splits.tEq`, `Splits.ctxEq`](Pools/Thms.lean) |

For the last row, check `Splits M C P Q` on every input part in `P a`,
at the names of the action and part, with the final pair in `Q a`.
The postcondition is supported by the action’s names. The pool results
use equivariant code, the support law W1, persistent actions, machine
equivariance and no invention of free names. Closed clients also use
equivariant formula semantics and an inhabited formula sort. Both thread
safety proofs follow from the step checks. No client-level equivalence
hypothesis is needed.

## One-way refinement and fresh names

The more general [`Rule`](Reduction/Defs.lean) works on two signatures
with common names, state algebra and result type. Read the implementation
on the left. Use `Reduces.fold` to build a well-founded comparison.

- `done` requires the same return and final part.
- `erase` checks every possible framed left step with fresh names.
  It must bind no names. The right side waits.
- `pair` matches each such left step by some right step in the **same**
  frame, binding exactly the same private names. Continue with those
  names added to the known set.
- `insert` provides a right step binding no names in every frame that
  fits the left part. This can be used in the reverse comparison.

For `erase` and `pair`, every frame fitting the left part must fit the
waiting right part, whose names must be known. For `pair` and `insert`
the right continuation is supported by the known names.

[`Reduces.replay`](Reduction/Thms.lean) preserves each `AShow`
observation from left to right. This includes an exit with the very
same bound names, reachability of an environment state, divergence at
an environment state and infinitely many marked environment moves.
The initial frame must fit and the starting name set must contain the
rule’s known names. In a common runtime use `Reduces.refNom` or
`Reduces.agreeNom`.

A raw step comparison alone does **not** exclude faults or blocking.
For equivariant fillings at a common hole type, supply both safety
derivations to [`Implements.tRef` and `Implements.ctxLe`](Pools/Thms.lean).
`has_of_triple` builds them from ordinary triples for heap contracts.
The typed first-segment order on safe, supported machine trees is exactly
nominal refinement by [`SSA.Machine.TRef.thrF_iff`](../PoolBisim/Thms.lean).
Use `SSA.Pool.Holed.le_of_tRef` or `equiv_of_tEq` for open clients.
The closed order includes fault freedom and inclusion of scheduler
outcomes, with possible divergence among the outcomes.

## Two examples

[Split addition](Add/Thms.lean) uses the additive resources of
[`PoolBisimCounter`](../PoolBisimCounter/Defs.lean). Adding 5 from 7
visits 9 and 12 and returns the sum of the receipts 2 and 3. Every
natural-number frame fits throughout. `Add.pull_step` reconstructs
the original primitive for **all** amounts. `Add.ctxEq` discharges
the machine and formula hypotheses for arbitrary heap preconditions.

[Release and reacquire](Gap/Thms.lean) uses Krishnaswami’s
`Machine.DetCounter.freeTake`. The atomic pullback faults on an absent
token and returns with the token held otherwise. It is local, the
implementation is equivariant, sequential outcomes agree on every
world, and the implementation is sequentially total on its precondition.
Yet `Gap.separates` distinguishes a finite observation, and
`Gap.peer_exit` and `Gap.no_peer_exit` distinguish a **completed** run.

| Step | Implementation | Peer | Token owner after the step |
| --- | --- | --- | --- |
| 1 | Release | | Neither |
| 2 | | Take | Peer |
| 3 | | Release and return | Neither |
| 4 | Take and return | | Implementation |

With the atomic action the peer cannot start. `Gap.no_room` rules out
waiting through the gap at the initial part. `Gap.not_uniform_take`
exhibits the frame in which reacquisition blocks. The example uses a
blocking take, so it does not refute a rule restricted to implementations
with no inhale or with uniform success at every intermediate state.

## Reproduce with the public import

Save the following as `/tmp/ConcurrentClient.lean`.

```lean
module
import Silmaril.SSA.ConcurrentMorphisms.Thms

open SSA SSA.ConcurrentMorphisms
open SSA.Ref.ImplementationMaps
open scoped Silmaril.SSA.PoolBisimCounter

-- Add 5 by adding 2 and 3. The receipts sum to 5 and the owned 7 becomes 12.
example (D : Finset ℤ) : Path Add.machine D (Add.code (Add.inc 5)) 7 5 12 :=
  Add.path _ _ _

-- Compare all four observations in an arbitrary changing frame.
example (E : SSA.Env ℤ ℕ) (q : E.Q) (D : Finset ℤ) (ob : AOb ℤ ℕ E.Q ℕ) :
    Add.machine.AShow E D (Add.code (Add.inc 5)) 7 q ob ↔
      (pull Add.machine Add.code).AShow E D (Tree.op (Add.inc 5)) 7 q ob :=
  (Add.path (Add.inc 5) 7 ∅).pull_iff (Finset.empty_subset _) ⟨7 + E.frame q, rfl⟩ ob

-- Both fillings have the postcondition and give equal outcomes in closed clients.
example (P : Add.sig.Act → Set ℕ) :
    Pool.Fill.CtxEq Add.machine Silmaril.SSA.PoolBisimCounter.sem
      (heapType P (Add.post P)) ∅ (filling Add.code) (filling Tree.op) :=
  Add.ctxEq P

-- A completed peer distinguishes the token implementation from its pullback.
open Machine Machine.DetCounter in
example (D : Finset ℤ) :
    let start := (Gap.peer, DetCounter.Tok.absent, DetCounter.Tok.absent)
    let finish := (Tree.ret (), DetCounter.Tok.absent, DetCounter.Tok.absent)
    let result := Nom.Res.mk ∅ ((), DetCounter.Tok.held)
    (mach ℤ).AExitsTo (Gap.beside ℤ) D (Gap.code Gap.refresh) .held start ∅ finish result ∧
      ¬ (Gap.spec ℤ).AExitsTo (Gap.beside ℤ) D (Tree.op Gap.refresh) .held start ∅ finish result :=
  ⟨⟨∅, (), .held, Gap.peer_exit D, rfl⟩, Gap.no_peer_exit D _ _⟩
```

From the repository root run

```bash
lake build --wfail +Silmaril.SSA.ConcurrentMorphisms.Thms
lake env lean -DwarningAsError=true /tmp/ConcurrentClient.lean
make check CHECK_TARGETS=+Silmaril.SSA.ConcurrentMorphisms.Thms
```

## Correspondence and limits

- `notes/lab-assertions-theory.md` §7.2 (H4) and
  `notes/lab-assertions-proof.md` §7.2 give the sequential pullback.
  [ImplementationMaps](../../../docs/projects/compilers/ssa-implementation-maps.md)
  defines `Code`, `collapse`, `pull`, `reduct` and the sequential
  institutional maps. The new comparison across machines is per action.
- `notes/concurrent/model.md` §§5.8, 5.12 and
  `notes/concurrent/theorems.md` (P4), (P6), (P8), (G6) give the
  observations and typed substitution problem. The proofs use
  [Krishnaswami’s action decomposition](../Krishnaswami/Par/GhostMoves/Thms.lean)
  and [Silmaril’s pool refinement](../PoolBisim/Thms.lean).
- `notes/concurrent/proofs-laws.md` (L3)(d) and
  [`lean/SSA/Thread/PsiRoLaws.lean`](../Krishnaswami/Thread/PsiRoLaws/Thms.lean)
  provide the original counterexample against a pure return. The atomic
  reduct and the borrowing peer above are new.

These are sufficient checks. The step rules do not characterize all
linearizable computations or justify unbounded silent retries. The
uniform path criterion is deterministic and creates no private names.
Contextual substitution is for Krishnaswami’s typed semantic programs
with holes in one runtime, including their fork and loop rules. There
is no general transport theorem for arbitrary threaded syntax between
two machines, changes of heap representation, or fair scheduling.
