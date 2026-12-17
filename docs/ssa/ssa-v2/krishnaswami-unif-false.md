# Loop uniformity for false-flag equations

[**Neel Krishnaswami**][notice] proves a way to use `fixUnif` at `false`
even when the simulation forgets names. At the standard SC model, a
derivable equation with this flag holds on pool runs under two restrictions
on the **whole rule set** `R`.

* `hA1` excludes `acquire1` at **both** flags.
* `hEE` excludes `eqEffectReg` and `eqEffectLab` at **true**.
  Both may remain enabled at false.

This result needs no pool-uniformity hypothesis, even if `R true .fixUnif`
holds. For **all** judgements, including true equations, the new theorem
also takes `R true .fixUnif → (poolEqRuns 𝔸).Unif`. Disabling just that
instance of `fixUnif` discharges the implication.

## Using the standard model

Import the [theorem header][api]. The rule set and derivations come from
[the total read-only calculus](krishnaswami-ro-tot-generic.md).
For example, this client allows arbitrary rules at false except `acquire1`.

```lean
module

import Silmaril.SSA.KrishnaswamiUnifFalse.Thms

open SSA SSA.Designated.SC.Std

example {R : Bool → SSA.V029ee33c.Ref.CRule → Prop}
    (noAcquire : ∀ b, ¬ R b .acquire1)
    (noTransfer : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (noUnifTrue : ¬ R true .fixUnif)
    {j : Vff77e904.Ref.CJudg (thr ℕ) (Vff77e904.SC.Std.eff ℕ)}
    (d : V029ee33c.Ref.CDerOn (specs ℕ).lift (Vff77e904.SC.Std.eff ℕ) (ax ℕ) R j) :
    V933cfb5a.Ref.CJudg.Sem (fun _ => poolEqRuns ℕ) j :=
  Vc89fc0e2.SC.Std.CDerOn.sound_std_unifTrue
    (fun hc => (noUnifTrue hc).elim) noAcquire noTransfer d
```

The [standard theorems][std] live in `SSA.Vc89fc0e2.SC.Std`.

| What you have | Theorem | What you get |
| --- | --- | --- |
| A false equation with `hA1` and `hEE` | `CEq.holdsRuns_std_false` | Equality on pool runs for either regions or labels |
| A pure label map, four threadwise label typings and the commuting round equation at thread equality (`teqEq`) | `CEqLab.fixUnif_teq_runs` | Equality of the two fixpoints on pool runs, with no flag or rule set |
| A proof `hF` for every derivable false equation and the uniformity implication at true | `CDerOn.sound_std_ofFalse` | The standard meaning of any derivable judgement |
| `hA1`, `hEE` and the uniformity implication at true | `CDerOn.sound_std_unifTrue` | The same meaning, with `hF` proved internally |

An equation denotes equality on pool runs. A partial typing gives validity on
runs. A total typing gives [guarded hereditary validity](krishnaswami-started-sc.md).
Both typings carry their effect clause on the order on runs.

## Why the induction needs both flags

An equation at false can feed effect transfer, and the resulting typing can
be a premise of a true equation. The [one-step theorem][step] in
`SSA.Vc89fc0e2.Ref` takes the permission `R b c` and a `CStep` with semantic
premises. Its full uniformity premise is `c = .fixUnif → (E b).Unif`.
`CDerOn.soundIn` recovers the previous signature by induction over these
steps. The previous implementation remains available under its own name.

[Three more theorems][generic] use the same namespace.

* `CEqJ.holdsRuns_pool_of_holds_pool` weakens the safety of both endpoints
  from threadwise safety to validity on runs. It keeps the pool comparison.
  The source's `EqSem.pool` here is Silmaril's `SSA.Designated.SC.EqSem.poolR`.
* `CDerOn.soundIn_ofFalse` reconstructs a derivation of the conclusion from
  the step's syntactic premises. For a false equation it applies `hF` to
  that derivation. Otherwise it uses the semantic premises and
  `CDerOn.soundIn_step`. In this branch a `fixUnif` step must have flag true.
* `CDerOn.sound_ofFalse` chooses the standard partial and guarded total
  safety relations while leaving the model and both equalities as parameters.

The generic induction retains the machine and specification hypotheses,
valid effects, nonblocking actions, flag-specific laws, order inclusion for
effect transfer, determinism and `UnifN` where required. It still needs the
partial and total read-only clauses when enabled and the inclusion of
partial safety in validity on runs.

At the standard model, `hF` follows independently by threadwise soundness
at false, inclusion of thread equality in pool equality and the endpoint
lemma above. The induction continues to interpret **both** flags on runs.
Reading thread equality directly as an `EqSemRuns` would require reflexivity
at every tree valid on runs, even where threadwise safety is unavailable.

## A simulation that drops a location

The [Silmaril client][client] maps a location to the unit exit. Projection of
a pair proves the round equation. `loopEqFalse` uses the unrestricted
`fixUnif` constructor. `dropsName` refutes the name-retention premise of
`fixUnifN` at location 3, with empty resources and a closed environment.
`bothReturn` computes both loop denotations for **every** location.

`falseRuns` and `directRuns` apply the derivation and semantic rules to
this example. `mixedRuns` uses a false equation in a typing for a true
equation. `bothFalse`, `oldTrue` and `newTrue` test the rule at both flags
and the previous standard theorem. The latter two take full uniformity.
These tests do not establish that this premise is necessary.

## Source and limits

Krishnaswami's *ssa-v2*, `notes/concurrent/invariant-safety.md` §7.12,
“`fix-unif` without `Unif`”, explains the argument at
`9728051193e1e74b4d169ae6119a061fe80903ed`.
The Lean increment at `c89fc0e23c4af994033f7f6d3bb2d546cc6bde33`
credits Claude Opus 5.5 as co-author. The [file hashes][files] cover
all five changed files, including the import list and layout guide.
The [name map][names] covers eight new theorems and the new proof of
`soundIn`. No definition changes. Silmaril supplies the versioned module
split, guide, example and verification tools.

The increment leaves full pool uniformity open. It does not prove necessity
of the two exclusions, uniformity from a round equation known only on runs,
or the analogous RA result. For a separate argument about infinite runs
after the loop thread leaves the pool, see [finite departure](krishnaswami-unif-left.md).

## Reproduce the checks

From the Silmaril root, run the scoped build, documentation test,
[ownership and axiom audit][audit], and both fresh kernel replays.

```sh
set -eu
m=Silmaril.SSA.KrishnaswamiUnifFalse.Thms
t=tests/ssa/krishnaswami-unif-false
d=$(mktemp -d)
make check CHECK_TARGETS="+$m"
node tests/ssa/krishnaswami/check_docs.cjs
lake env lean -DautoImplicit=false -DwarningAsError=true -R "$t" -o "$d/Client.olean" "$t/Client.lean"
lake env leanchecker --fresh "$m"
lake env sh -ec '
  export LEAN_PATH="$1:$LEAN_PATH"
  lean -DautoImplicit=false -DwarningAsError=true --run "$2/Audit.lean"
  leanchecker --fresh Client
' sh "$d" "$t"
```

To repeat the [cross-compiler comparison][compare], set `SSA_V2` to a clean
checkout at the Lean pin. Use the toolchain of each directory. The following
commands use the public cumulative comparison driver and base name map at a
fixed revision, checking both SHA-256 digests before use.

```sh
(cd "$SSA_V2/lean" && lake build --wfail +SSA.SC.Std.SoundUnifFalse)
ref=33de82b88008215e5467b24ed8db041b9c73fcb0
for f in Declarations.lean names.tsv; do
  git show "$ref:tests/ssa/cumulative/$f" > "$d/$f"
done
python3 "$t/compare.py" "$SSA_V2" "$d"
```

The comparison checks the nine named signatures and proof terms structurally
under the name map, ignoring local binder names, metadata and expression
sharing. It checks argument names separately. The audit checks that each
forwarding theorem applies its implementation unchanged. For the signatures and
their dependencies it checks 1,656 declaration kinds and types, 710
definition values and 28 recursors, allowing kernel definitional equality.
The SHA-256 of the normalized comparison of the nine theorems is
`5b962fbea56183a774f3b3ec7be72b895a3b2d114adba9743afff818edccc1b3`.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../Silmaril/SSA/KrishnaswamiUnifFalse/Thms.lean
[std]: ../../../Silmaril/SSA/KrishnaswamiUnifFalse/Std/SoundUnifFalse/Thms.lean
[generic]: ../../../Silmaril/SSA/KrishnaswamiUnifFalse/Conc/SoundUnifFalse/Thms.lean
[step]: ../../../Silmaril/SSA/KrishnaswamiUnifFalse/Conc/SoundRunsOrder/Thms.lean
[files]: delta-unif-false.tsv
[names]: unif-false-names.tsv
[client]: ../../../tests/ssa/krishnaswami-unif-false/Client.lean
[audit]: ../../../tests/ssa/krishnaswami-unif-false/Audit.lean
[compare]: ../../../tests/ssa/krishnaswami-unif-false/compare.py
