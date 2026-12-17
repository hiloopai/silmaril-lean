# Base S2 and S7 · What a unit observation forgets

Neel Krishnaswami’s *ssa-v2*, [notice](../../../../NOTICES/KrishnaswamiSSA/README.md),
`80df7eaef18731316a51ccf036a32b6eb662b033`.
Compare `notes/lab-assertions.md` §§3.8, 4.8, 4.10 and 6.1,
`notes/lab-assertions-theory.md` §§1.3 and 8.3, and
`lean/SSA/Ref/Sound.lean`. These are new proofs in the base calculus.

**A functional observation can lose heap precision even when its only
possible answer is unit.** Keep all five original contracts of
`Std.specs`, the empty axiom table and `HeapTypicality.effects`.
The impossibility results about typings allow any effect algebra.

| Question | [Public API in `SSA.BasePreservation.Coarse`][api] |
| --- | --- |
| S7, observation to substitution | **Yes.** [`contract`][elim] takes functionality and the resource premise of `observeLaw`. It preserves mode, precondition, exit and effect and gives the equation. `contract_unit` needs only the original typing. |
| S7, reverse at the same contract | **No.** [`reverse`][class] verifies both written premises, gives the substituted side a total deterministic nonblocking typing, and excludes every typing of the observation. `inspect_iff` gives the exact exit test on pointer cells. |
| S2, strengthen the producer exit for replacement | **Iff all caller environments have empty name support** for this program. [`issue_iff`, `visible`, `target_iff`, `last_iff`][class] cover arbitrary substitutions from the empty context. The last-rule test needs the two caller typings. |
| S2, preserve the equation | **Yes for forwarding**, by `weaken`, even when no proof can end in replacement. [`call`][prog] also works with a `Live.Tracked` body typing at the transported exit beside the actual caller frame. |

## Why the directions differ

At an observation, the chosen witness must agree with the local one
on every input satisfying the resource premise. Both footprints fit
in the same heap. Functionality forces agreement. The [induction][elim]
uses the local typing to recover a footprint even **under** a frame
or active read-only invariant. It reconstructs effect transfer using
the observation equation.

In the [reverse test][defs], a cell points to itself. Reading and
freeing it can promise that very pointer. The observation footprint
accepts the cell with **any** pointer stored there. It occupies the
entire input heap. The [exit test][probe] checks the continuation on
each such heap. An [actual run to the empty heap][runs] excludes
both a nonempty frame and an outer read-only proof. Thus on each
inhabited input the exit must accept every pointer and the empty heap.

## Why this does not refute S2

The producer generates a name, allocates a cell containing its
pointer, observes unit as above, reads the cell and frees it. In the
empty context every pointer is fresh. In a context containing an
address the stronger exit excludes at least one pointer. Even though
the actual runs still meet that exit ([`Site.valid_target`](base-escape.md)),
the syntax cannot promise it. There is **no inhale** in this producer
and its closed typing is regular.

[`compare` and `certificate`][prog] eliminate the observation
at the *old* exit and certify the remaining heap program.
[Transport and transitivity](base-inhale-new.md) recover the equation
with the observation still present. This differs from the
[imprecise allocation example](../../guides/ssa-base-structure.md#counterexample-to-general-weakening-13),
where the allocation contract changes and the equation itself fails.

A different [inline observation](inline-independence.md) refutes S2 with these five contracts.
The S7 theorem eliminates a **head** observation. The continuation
may contain parallel code. It supplies no equation congruence for
[rewriting inside either thread](base-par-beta.md).

## Public client

```lean
import Silmaril.SSA.BasePreservation.Coarse.Thms

open SSA SSA.Ref SSA.BaseStructure SSA.BasePreservation
open SSA.BasePreservation.Escape (Addr Proven)

example :
    let j := ((Coarse.forward ℕ [Addr]).site .detNb .none).equation
    Proven j ∧ ¬ Step (SSA.Std.specs ℕ) (HeapTypicality.effects ℕ) Proven .replace j :=
  ⟨Coarse.forward_eq _, Coarse.no_last _⟩

example (A : SSA.Std.sig.Ty) :
    Proven (wk A ((Coarse.forward ℕ []).site .detNb .none).equation) :=
  (Coarse.weaken A).2.1

example {Γ : Ctx SSA.Std.sig} {l : SSA.Std.sig.LTy}
    {L : LTyR (SSA.Std.model ℕ) Γ l} {P : Assn (SSA.Std.model ℕ) Γ}
    {Q : Assn (SSA.Std.model ℕ) (.unit :: Γ)} {r : RTm (SSA.Std.model ℕ) (.unit :: Γ) l .reg}
    {m : Mode} {ε : Fx} (d : Proven (.reg m L (.observe .unit Q r) P ε)) :
    Proven (.reg m L (r.subst₁ .unit) P ε) :=
  (Coarse.contract_unit d).1

#check Coarse.reverse ℕ
#check Coarse.inspect_iff
#check Coarse.issue_iff
#check Coarse.last_iff
```

```sh
mod=Silmaril.SSA.BasePreservation.Coarse.Thms
lake build --wfail +$mod
lake env leanchecker --fresh $mod
```

[api]: ../../../../Silmaril/SSA/BasePreservation/Coarse/Thms.lean
[defs]: ../../../../Silmaril/SSA/BasePreservation/Coarse/Defs.lean
[elim]: ../../../../Silmaril/Proofs/SSA/BasePreservation/Coarse/Contract.lean
[prog]: ../../../../Silmaril/Proofs/SSA/BasePreservation/Coarse/Programs.lean
[probe]: ../../../../Silmaril/Proofs/SSA/BasePreservation/Coarse/Probe.lean
[runs]: ../../../../Silmaril/Proofs/SSA/BasePreservation/Coarse/Outcomes.lean
[class]: ../../../../Silmaril/Proofs/SSA/BasePreservation/Coarse/Classification.lean
