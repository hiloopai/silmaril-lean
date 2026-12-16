# M9 by moving the loop header

**Neel Krishnaswami** posed the fix-ignores problem in *ssa-v2*, base
§4.9, and proved the deterministic semantic case in theory/proofs §5.5.
See the [notice][notice] for revision `80df7eaef18731316a51ccf036a32b6eb662b033`
and the [semantic guide][semantic] for the three note hashes. The derivations,
self-loop and one-carrier counterexample below are new.

**Result.** The original loop rule derives M9 for a standard points-to cell
with the two §4.8 free equations, even for nondeterministic, possibly
divergent rounds. The same proof works for any precise part whose removal
absorbs a preceding reset. Global availability suffices without either
signature equation. The [unrestricted derivability question][ledger]
remains open.

## Proof index

Names below are in `SSA.ResetSimulation`. Equations in the first five rows
are derivations in the port's unchanged [`Ref.Der`][der].

| Pinned claim or proof step | Public result and scope |
| --- | --- |
| Base §§4.6, 4.9. Simulate the original loop. | [`simulator`, `factor`, `square`, `fix_ignores`][api] use a total, deterministic removal label. Neither round needs a deterministic or nonblocking effect. |
| Theory §1.6 (S4). Substitute at recursive exits. | [`cuts`, `fix_scoped`][api] derive all three cut typings from one scoped body. |
| Base §§3.10, 4.8. Cancel an inhale followed by an exhale. | [`available_cancel`][api] uses global `Avail`. Room in the vacated state suffices for [semantic cancellation][refill]. The syntactic rule has a stronger premise. |
| Base §4.8. Free an owned cell after havoc. | [`Cell.not_available`, `absorb`, `cell_cancel`, `fix_ignores`][cell] work at a pure address that may depend on the argument. [`Cell.signature`][sig] registers only free-exhale and havoc-free for unused unit results and tails typed under `Std.specs`. `Cell.schema_valid` and `Cell.sound` prove validity on every frame. |
| New test beyond a decreasing body or an entry prefix. | [`Spin.premise`, `equation`, `diverges`, `nondeterministic`, `no_det_entry`][spin]. The body simply jumps back with the same argument and heap. The original round is deterministic. Its reset back edge can choose different contents. The [invariant is inhabited][heap]. |
| Theory §§3.11–3.12. Would totality and idempotence suffice for an arbitrary change of state? | **No.** [`Boundary.idempotent`, `square`, `simHyp`, `lost_divergence`][boundary] separate this generalization on the nominal tree machine. |

## Why removal works

Write composition in execution order. Let `E` exhale the precise
`Q(x)`, `I` inhale it, and `H = E I`. Write `[1,f]` for the pair
that leaves ordinary exits alone and runs `f` at the **next** recursive
argument. The [syntax][defs] keeps the argument across both ghost steps.

1. The only round equation supplied is §4.9's
   `t [1,H] = H t [1,H]`, at invariant `P ∗ Q`.
2. Postcompose both sides with `[1,E]`. The local equation
   `H E = E` at the remainder stoup reduces the two recursive arms.
   The resulting square is `t [1,E] = E (I t [1,E])`.
3. Apply §4.6 `fixSim` with simulator `E` and second body `I t [1,E]`
   at invariant `P`. Only `E` must be total with a deterministic
   one-round effect. The second loop can block on arbitrary remainders.
4. The original loop equals `E` followed by that second loop. Prefix
   both sides with `H` and reuse `H E = E`. This proves the entry
   equation for the **original** loop with its original exit handler.

For cells the proof of `H E = E` replaces removal by free, absorbs
the havoc and replaces free by removal. `Std.specs` alone has an empty
equation field. The [heap proof][heap-proof] checks both registered
schemas without assuming either equation or the loop conclusion.

## Limits

The generic proof requires effect substitution, precision, name-free
argument values for weakening, the two partial typings, the three cut
typings, the round equation, and determinism of exhale followed by effect
`1`. The environment may contain names. With a structural effect algebra,
`Scoped … True` excludes read-only invariance on the active stoup and
supplies the cuts. The heap theorem also supplies the effect facts.

The extra resource law concerns a single jump after removal, independently
of the body. We have no derivation from precision alone, or proof that
such a derivation is impossible. [General semantic M9][semantic] already
covers arbitrary precise parts. The new [counterexample][map] has a coin
state and finite countdown states. Reset maps the coin to any countdown
and fixes each countdown. It is idempotent even as a tree. The square
holds on every heap, yet resetting before iteration loses the infinite
coin run. This map changes the argument and cannot be precise havoc.
It gives no nonderivability assertion about §4.9.

## Reproduce

[Public clients][client] combine the hypotheses, derive the heap equation,
exclude a deterministic annotation and check the counterexample.

```sh
root=Silmaril.SSA.ResetSimulation.Examples
lake build --wfail "+$root"
make check CHECK_TARGETS="+$root"
lake env leanchecker --fresh "$root"
```

```lean
import Silmaril.SSA.ResetSimulation.Examples

open SSA.ResetSimulation

#print axioms fix_scoped
#print axioms Cell.fix_ignores
#print axioms Cell.sound
#print axioms Spin.equation
#print axioms Boundary.simHyp
#print axioms Boundary.lost_divergence
```

[notice]: ../../../../../NOTICES/KrishnaswamiSSA/README.md
[semantic]: ../../../../../Silmaril/SSA/FixIgnores.md
[ledger]: ../assertions.md
[der]: ../../../../../Silmaril/SSA/Krishnaswami/Ref/Sound/Defs.lean
[refill]: ../../../../../Silmaril/SSA/ResourceLaws/Refill/Thms.lean
[heap]: ../../../../../Silmaril/SSA/FixIgnores/HeapExample/Thms.lean
[defs]: ../../../../../Silmaril/SSA/ResetSimulation/Defs.lean
[api]: ../../../../../Silmaril/SSA/ResetSimulation/Thms.lean
[sig]: ../../../../../Silmaril/SSA/ResetSimulation/Cell/Defs.lean
[cell]: ../../../../../Silmaril/SSA/ResetSimulation/Cell/Thms.lean
[heap-proof]: ../../../../../Silmaril/Proofs/SSA/ResetSimulation/Heap.lean
[spin]: ../../../../../Silmaril/SSA/ResetSimulation/Spin/Thms.lean
[boundary]: ../../../../../Silmaril/SSA/ResetSimulation/Boundary/Thms.lean
[map]: ../../../../../Silmaril/SSA/ResetSimulation/Boundary/Defs.lean
[client]: ../../../../../Silmaril/SSA/ResetSimulation/Examples.lean
