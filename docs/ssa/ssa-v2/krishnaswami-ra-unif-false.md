# Which equations require pool uniformity under release–acquire?

[**Neel Krishnaswami**][notice], *SSA-v2*, revision
`75aa59107120adcbee0f0e0c519e08f731ad7f66`, with assistance credited
to Claude Opus 5.5. His [three theorems][api] let a standard
release–acquire (RA) derivation use `fixUnif` at flag `false` without
proving pool uniformity. The tradeoff is a restriction on whole-lock
acquisition and on [which equations can transfer an effect][flags].

## Choosing the soundness theorem

On a standard heap with infinitely many names and decidable name equality,
let `Rl b k` mean that rule `k` is enabled at flag `b`. The flag of an
equation is independent of whether a typing is partial or total.
The table compares the two theorems **at this source revision**,
where both use the [calculus with the total read-only rule][rules].
The earlier Silmaril port `SSA.V933cfb5a.RAV.sound_ra_std` has
the same two-flag uniformity premise and predates that rule.

| Rule | Earlier `sound_ra_std` | `sound_ra_std_unifTrue` |
| --- | --- | --- |
| `fixUnif` at `false` | Supply pool `Unif` if enabled | Allowed without pool `Unif` |
| `fixUnif` at `true` | Supply pool `Unif` if enabled | Same requirement (`hU`) |
| `acquire1` | No exclusion | Excluded at **both** flags (`hA1`) |
| `eqEffectReg`, `eqEffectLab` | No exclusion | Excluded when the **premise equation** has flag `true` (`hEE`) |

The ordinary `acquire` and name-preserving `fixUnifN` remain available.
These hypotheses concern the selected rules, even for a derivation that
does not use them. If `Rl true .fixUnif` is false, the new route needs
no proof of `Unif`. Enabling that rule at `true` asks for the **same**
unrestricted pool property as before.

## Why the SC result suffices

Krishnaswami’s `notes/concurrent/invariant-safety.md` §7.12 explains
the sequentially consistent (SC) argument. Under `hA1` and `hEE`,
derivable equations at `false` hold at thread equality at a type,
which validates uniformity for arbitrary pure maps. Thread equality
implies equality of pools on runs. The SC induction can use this fact
for the entire `false` equation without assuming uniformity of pool
equality there.

The RA addition to §7.12 and `notes/concurrent/ra/README.md` uses
`CJudg.semIn_raRunsTotCl` to carry the [SC result][sc] to RA.
The selected interpretation checks partial validity on erased runs
and hereditary total validity with the fitting-start guard. Effects
and equations use SC semantics. The equation relation at **both**
flags is `poolEqRuns`.

At this pin, full pool uniformity and the extension without the
two exclusions remain open. Krishnaswami gives no counterexample
to that extension and does not claim either exclusion is necessary.
The result gives no new equality of native RA schedules.

## The two closed-program theorems

Both require a derivation of a closed region and an entry proof for
**every** heap in `Pre` with empty tokens and obligation `obs ⊤ ∅`.
On the non-atomic history machine `overT`, `upPre` requires the owned
memory to erase into `Pre` and be current at the input view. The
[framed scheduler contracts][triple] quantify over compatible frames.

- `run_triple_std_unifTrue` uses a partial typing with return assertion
  `Q`. It rules out faults. Each exit has a fresh representative
  preserving the frame and extending the view, with an owned part
  satisfying the lifted `exitPost Q (obs ⊤ ∅)`.
- `run_tripleTotal_std_unifTrue` requires the total typing to return
  `obsA ⊤ ∅ ∗ Q`. It uses standard nonblocking, reports `exitPostT Q`
  and also rules out divergence and deadlock.

The operator `plusR` permits extra memory outside the reported part.
These conclusions do not cover arbitrary atomic machines.

## Import and check

```lean
module

import Silmaril.SSA.KrishnaswamiRAUnifFalse.Thms

open SSA SSA.Designated.SC.Std

example {Rl : Bool → V029ee33c.Ref.CRule → Prop}
    (off : ¬ Rl true .fixUnif) (a1 : ∀ b, ¬ Rl b .acquire1)
    (ee : ¬ Rl true .eqEffectReg ∧ ¬ Rl true .eqEffectLab)
    {j : Vff77e904.Ref.CJudg (thr ℕ) (Vff77e904.SC.Std.eff ℕ)}
    (d : V029ee33c.Ref.CDerOn (specs ℕ).lift (Vff77e904.SC.Std.eff ℕ) (ax ℕ) Rl j) :
    j.SemIn (V933cfb5a.Ref.raRunsTotClSafety (RAV.overT ℕ) specs_valid)
      (fun _ => poolEqRuns ℕ) :=
  V75aa5910.RAV.sound_ra_std_unifTrue (fun h => (off h).elim) a1 ee d
```

The [Silmaril client][client] derives a loop equation by projection,
uses both effect transfers at `false`, and applies the native partial
triple. It also checks Krishnaswami’s allocation/read/free equation at
both flags, under the previous and new rule sets, and a total exit
returning 7. `loopReturns` identifies the projected loop with this
exit by denotation. `initialized` exhibits a returning schedule from
the lifted empty heap. `earlierGuard` and `whenEnabled` check when
the uniformity premise reduces to full `Unif`. `projectionTrue`
derives the same loop equation at `true`. `projectionTrueRuns`
checks that the weaker guard no longer typechecks and then uses
full `Unif` to interpret that derivation. These clients and the
comparison tools are independent additions.

```sh
m=Silmaril.SSA.KrishnaswamiRAUnifFalse.Thms
t=tests/ssa/ra-unif-false
d=$(mktemp -d)
prev=Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.EqExample.Thms
cur=Silmaril.SSA.KrishnaswamiRoTot.SC.Std.EqExample.Thms
make check CHECK_TARGETS="+$m +$prev +$cur +Silmaril.SSA.NativeRATotal.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true --root="$t" -o "$d/Client.olean" "$t/Client.lean"
lake env bash -c 'LEAN_PATH="$1:$LEAN_PATH" leanchecker --fresh Client' _ "$d"
python3 "$t/check.py"
```

## Source correspondence

The [name table][names] records every declaration in
`lean/SSA/RA/SoundUnifFalse.lean`. Its Git blob is
`d6b7a938aee8a84721499523acae72bb9693ac9e` and SHA-256 is
`68641b36b130aa6f617b80858499850d5a0912c751094c9da0c2ac8a09edf2df`.
The parent is `c89fc0e23c4af994033f7f6d3bb2d546cc6bde33`.
The new file has three short proofs and no definitions. The
[versioned header][api] leaves the earlier imports and declarations
intact. In the two triples, the local name `R` fixes the designated
SC machine type of `overT`. Writing `R.toErasure.upQ` selects the
source postcondition constructor. These spellings keep Lean from
inferring earlier versions of the signature and constructor.
The author also registered the file in `lean/SSA/RA.lean` and
updated `lean/LAYOUT.md`.

The [audit][audit] checks owners and transitive axioms.
The [comparison][check] checks the types and proof terms against
SHA-256 digests of the compiled, unsplit source. It preserves binder
kinds, bound variables, universe arguments and projection indices.
It ignores elaborator metadata and macro scopes and translates
versioned constant names. With a local build of the source at this
pin, add `--reference PATH` pointing at its Lean project to compare
the full expressions as well.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../Silmaril/SSA/KrishnaswamiRAUnifFalse/RA/SoundUnifFalse/Thms.lean
[sc]: ../../../Silmaril/SSA/KrishnaswamiUnifFalse/Std/SoundUnifFalse/Thms.lean
[triple]: ../../../Silmaril/SSA/Krishnaswami9BA/RA/PoolAdequacy/Defs.lean
[flags]: krishnaswami-eq-effect.md
[rules]: krishnaswami-ro-tot-generic.md
[client]: ../../../tests/ssa/ra-unif-false/Client.lean
[check]: ../../../tests/ssa/ra-unif-false/check.py
[audit]: ../../../tests/ssa/ra-unif-false/Audit.lean
[names]: ra-unif-false-names.tsv
