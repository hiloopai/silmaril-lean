# Strengthening a partial postcondition on SC runs

**Which lockset does the exit assertion use?** A pool result records a
value and a part (machine state and thread tokens). The obligation
token belongs to the calculus. Its level is fixed, but in partial mode
[`postP`][post] accepts the result if *some* exit lockset works.
Two accepted assertions can use different witnesses.

[Neel Krishnaswami][credit], *ssa-v2*, `notes/lab-assertions-fork.md`
§9, **decision 69** at `259dd30857d2f9188fbfc7e00497ddec75556af3`,
chooses the following premise for the partial rule. Changing only the
lockset must preserve the added assertion `F'`. An assertion about
the heap, a handle, a lock or a token at level `m` with arbitrary
lockset passes. Requiring the exact lockset generally fails. The
[total postcondition][total] keeps tracking the exit lockset.

## Which read-only proof applies?

| Premise | What follows |
| --- | --- |
| **Segment effect** in [K3](../run-invariance.md) | With W1, the segment post puts the exit in `L` at the **entry token**. Both `L` and `F'` may inspect its lockset. |
| **Order on runs** in [Krishnaswami’s L1][l1] | Given a valid region, W1 and comparison below a return or bottom at each input, `scRuns_roInv_leRet` suffices if either `F'` or every exit of `L` ignores the lockset. Decision 69 chooses the first alternative. |
| **Unchanged pool part** in [Silmaril’s `Locksets.region`][api] | On inputs in `P ∧ F'`, check that every result restores the part and every reset of the entry lockset satisfies `F'`. With W1 and the original run triple, strengthen by `F'` and add any compatible frame. Runs may return different values or yield no result. |

W1 is the support law for joins. The last two rows give safety on
runs. They do not derive a segment effect, termination or a typing.
Krishnaswami’s [counterexample][counter] is an immediate return.
The entry assertion fixes one lockset and the exit post fixes another.
The unstrengthened triple is valid. The conjunction has no witness.

## An exact test at one input

Fix a tree, a holding, known names and **one valid partial triple**.
By [`Locksets.uniform_iff`][api], every valid semantic exit post can
be strengthened by `H` if and only if every reachable outbox result
satisfies `H` with the entry token reset to **every** finite lockset.

The forward proof tests posts that prescribe a lockset and leave the
value and part unrestricted. Conversely, take the witness of the given
post and apply the result test at that lockset. If there is no token,
resetting it does nothing. No W1 or termination premise is needed.
A *particular* post needs only one common witness per result. The
necessity claim quantifies over all semantic posts. It makes no
assumption that the syntax can express all of them.

## Example

This [indexed calculus][designated] client adds a post that fixes the
returned part and the token level. It leaves the lockset free. Save it
as `Client.lean`.

```lean
module

import Silmaril.SSA.Refinement.RunOrder.Locksets.Thms

open SSA SSA.Designated.Ref SSA.Designated.SC SSA.Refinement.RunOrder

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W}
  {T : ThrModel I.toInterpretation N} {l : S.LTy} {D : Finset A}
  {c : T.Tr (I.lab l)} {p : Part A W T.Fml} {Q : PostL T l}

example (m : WithTop ℕ) (O : Finset ℕ)
    (h : ValidP Q D c (p, Obs.obs m O))
    (same : Pool.ValidRuns I.Mt T.sem (fun _ => {y | y.2 = p}) (fun _ => ∅) D c p) :
    ValidP (fun x => Q x ∩ {r | r.1 = p ∧ ∃ U, r.2 = Obs.obs m U})
      D c (p, Obs.obs m O) :=
  Locksets.unchanged h same (fun U => ⟨rfl, U, rfl⟩)

#print axioms Locksets.uniform_iff
#print axioms Locksets.region
```

```sh
m=Silmaril.SSA.Refinement.RunOrder.Locksets.Thms
make check CHECK_TARGETS="+$m"
lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean
lake env leanchecker --fresh "$m"
```

## Source and release boundaries

The client uses Krishnaswami’s designated calculus at `311db28d`.
For L1 and its counterexample in `SSA.Designated.Ref`, import
`Silmaril.SSA.KrishnaswamiErasure.Conc.RoRuns.Thms` from
[the release at `38a3f6c3`](../krishnaswami-erasure.md).
Through `e1c9a969d8662a7874e43c213ab8629bf233c266`,
decision 69 changes the plan. The text of the rule in concurrent
syntax §3.9 and the Lean constructor are unchanged. No earlier
typing acquires the new premise.

Three notes change after [`da1f1f58`](run-order-da1f1f58.md). Besides the plan, the Lean index
records six lemmas moved to generic modules. The CAS note §8.2
records the replacement of eight `rSafeD_*` rules for thread nodes
by `rSafeX_*` with the empty clause family and `rSafeX_none_iff`.
The seven `raPart_*` thread laws keep their statements.
Earlier Silmaril imports remain available.

**16 December 2026.** Krishnaswami revised the rule text at
`502daa029a04b48c94256811225a200fd8b049cf` and the Lean constructor
at `e12336bd2bf1086fc0c25a4b0fdf748215ba19a5`. In
`lean/SSA/Generic/Calculus/Conc/Rules.lean`, `CDer.roInv` now asks for
`μ = .part → F'.LocksetFree`. The [designated client](../designated-runs.md)
explains why the earlier segment proof works without this hypothesis.

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[designated]: ../krishnaswami-designations.md
[post]: ../../../../Silmaril/SSA/KrishnaswamiDesignations/Conc/Valid/Defs.lean
[total]: ../../../../Silmaril/SSA/KrishnaswamiDesignations/Conc/ValidTot/Defs.lean
[l1]: ../../../../Silmaril/SSA/KrishnaswamiErasure/Conc/RoRuns/Thms.lean
[counter]: ../../../../tests/ssa/krishnaswami/Erasure.lean
[api]: ../../../../Silmaril/SSA/Refinement/RunOrder/Locksets/Thms.lean
