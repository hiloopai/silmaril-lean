# SC soundness with the fitting-start guard

[**Neel Krishnaswami**][notice] wrote the semantics, calculus and proofs
in *ssa-v2*. At `933cfb5aff9ca6264a259df42209cfcd84a2c1f3`,
a total typing uses hereditary validity with a guard at every ordinal
stage. The standard soundness theorem and the closed scheduler theorem
both use this interpretation. Silmaril preserves the earlier readings
and supplies the versioned imports, proof adaptations, clients and checks.

## Use the guarded interpretation

```lean
import Silmaril.SSA.KrishnaswamiStartedSC.Std.TotCl.Thms

#check SSA.V933cfb5a.Ref.CJudg.Safe
#check SSA.V933cfb5a.Ref.CJudg.Sem
#check SSA.V933cfb5a.SC.Std.CDerOn.sound_std
```

The [standard client][client] extracts safety of an arbitrary judgement
on the existing carrier from `(Ref.CJudg.Sem.valid (SC.Std.CDerOn.sound_std hU h)).1`
in `SSA.V933cfb5a`. Write the versioned names explicitly. Field notation
on the shared `SSA.Vff77e904.Ref.CJudg` can select a historical meaning.
The derivation `h` uses `SSA.Va743ddf4.Ref.CDerOn`.

| Judgement | `Ref.CJudg.Safe` | `Ref.CJudg.Sem E` |
| --- | --- | --- |
| Total region or label | Valid in `SSA.V5f8fd950.Ref.scTotCl T` | Safety and the effect on runs |
| Partial region or label | Valid in `scRuns T` | Safety and the same effect |
| Region or label equation at flag `b` | Both sides valid on runs | Equality on runs in `E b` |

`SSA.TotalMode.Ref.CJudg.Sem` still selects the [earlier hereditary
relation][early]. `Ref.CJudg.SemLvl.sem` takes the level-indexed
interpretation to the guarded one. No converse is required.

## Why the guard reaches the proof

A start witnesses a known, fitting one-thread pool beside an environment
at some extension of the known names. The thread need not be able to step.
Run validity is required everywhere. **At each stage with a start**, the
tree must admit a total unfolding or a prefix replacement under a supported
continuation at a smaller ordinal. Without a start, support suffices.
`SC.Std.totCl_bot_no_start_std` exhibits bottom at a free lock whose
invariant demands two copies of the same exclusive heap cell. This tree
fails every original total triple. The example makes no separation claim
at a fitting input.

The [joint induction][induction] takes equivariance, no invention of
names, support of joins (W1), locality, valid specifications and action
effects, and exclusion of `some ∅` as a primitive outcome. It checks
laws, order inclusion for either effect transfer, determinism, full
uniformity and restricted uniformity separately wherever the rule set
enables them at flag `b`.

* For pool determinism, choice gives the forward order. The reverse
  order uses `detConvStart` and guarded `TotCl.not_divAt` at a fitting
  configuration with a compatible stop post.
* Read-only discard splits on existence of a start. Local fork laws
  use `CTotEndsS` at fitting starts. The stronger `TotClLocalEnds` is
  recorded as a proposition and is **not a soundness hypothesis**.
* The standard model supplies the laws, determinism, order inclusion
  and restricted uniformity. The sole remaining rule obligation is
  `∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif`. At this pin `roInv` is
  still a partial typing rule.

For a closed region, an equation at either flag transports guarded
validity from right to left. The typed exit must carry the empty-lockset
token and each admitted heap must satisfy the input assertion.
`run_tripleTotal_below_std` gives the framed total scheduler triple.
The equation and typing can use different exit types. The client proves
this for allocation, read and free from the empty heap, disabling only
`fixUnif`. This component proves no RA scheduler or erasure result.

## Which declarations depend on the change?

The four files below have identical bytes at
`1fa142a65bbc71a2af6027c6ee2c1b26ea4eb172` and `933cfb5a`.
The change to `SC.Pool.TotClO` at `5f8fd950` propagates through their
imports. The `lean/SSA/SC` tree at `99f14096` and `933cfb5a` is
`5ec7d843824613a0871749a6b74047e99dfb23ef`.

| Source under `lean/SSA/SC` and corresponding public header | Additional declarations reached |
| --- | --- |
| [Conc/TotClSound][joint] | [Four definition bodies][defs] and 17 theorem statements |
| [Std/TotCl][std] | Seven theorem statements |
| [Std/TotClEnd][end] | The guarded premise of one scheduler theorem |
| [Std/ClosedBelow][below] | Two proofs only. Both scheduler statements are unchanged. |

Replacing the lower-level names alone exposes **22 direct mismatches**.
These are the bodies of `Ref.CJudg.Safe` and `Ref.TotClLocalEnds`
and 20 theorem types. Seven more depend on those changes. In
`Ref.CJudg` they are the bodies of `Valid` and `Sem`, then the
types of `Sem.valid`, `SafeLvl.safe`, `ValidLvl.valid` and `SemLvl.sem`.
The seventh is `SC.Std.CDerOn.sound_std`. Its conclusion still says
`Sem`, so checking its type without checking what `Sem` means misses
the guard. The two scheduler proofs complete the inventory.

The [inventory][inventory] gives source locations, predecessor names
and the first affected part of each declaration. The [map][map] replaces
**31 exact keys**. Keep other mappings, including the lower-level
`KrishnaswamiStartedTotal` names, level results and carrier constructors.
Import the [umbrella][all] for all four modules.

## Check the result

```sh
t=tests/ssa/krishnaswami-started-sc
topic=Silmaril.SSA.KrishnaswamiStartedSC.Thms
old="tests/ssa/local-ends/Client.lean tests/ssa/krishnaswami-total-mode-sc/Client.lean
tests/ssa/started-total/Client.lean tests/ssa/started-total/ForkJoin.lean"
targets=$(sed -n 's/^import /+/p' $old "$t/Client.lean" | sort -u | paste -sd ' ')
make check CHECK_TARGETS="$targets +Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.TotCl.Thms"
for f in $old; do lake env lean -DautoImplicit=false -DwarningAsError=true "$f"; done
out=.lake/build/lib/lean/$t
mkdir -p "$out"
lake env lean -DautoImplicit=false -DwarningAsError=true -o "$out/Client.olean" "$t/Client.lean"
lake env lean -DautoImplicit=false -DwarningAsError=true --run "$t/Audit.lean"
lake env leanchecker --fresh "$topic"
lake env leanchecker --fresh 'tests.ssa.«krishnaswami-started-sc».Client'
node tests/ssa/krishnaswami/check_docs.cjs
```

The [public audit][audit] compares all predecessor types including
binder annotations after substituting the guarded predicates. It checks
the four definition values by kernel conversion, both scheduler proof
routes, unique ownership, visibility and transitive axioms.

To reproduce the [dependency trace][reach], set `AUTHOR_LEAN` to a local
Lean 4.34.0 build of the pin with all SC modules compiled.

```sh
root=$PWD
cd "$AUTHOR_LEAN"
lake env lean -DwarningAsError=true -R "$root" --run \
  "$root/tests/ssa/krishnaswami-started-sc/Reach.lean" \
  "$root/docs/ssa/ssa-v2/started-total-names.tsv" \
  "$root/docs/ssa/ssa-v2/started-sc-reached.tsv"
```

This check fingerprints 428 SC modules, their 225 other SSA imports
and three project files. Following types and definition bodies reaches
130 located SC names. Following proofs adds two. Of the 132, the
pool and calculus layer already covers 94 named declarations and seven
generated members of `GoodCl`. The check also traces from every name
in that layer. It assumes the compiled files correspond to the checked
inputs. It does not compare proof terms across Lean versions.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[early]: krishnaswami-total-closures.md
[induction]: krishnaswami-sound-in.md
[all]: ../../../Silmaril/SSA/KrishnaswamiStartedSC/Thms.lean
[defs]: ../../../Silmaril/SSA/KrishnaswamiStartedSC/Conc/TotClSound/Defs.lean
[joint]: ../../../Silmaril/SSA/KrishnaswamiStartedSC/Conc/TotClSound/Thms.lean
[std]: ../../../Silmaril/SSA/KrishnaswamiStartedSC/Std/TotCl/Thms.lean
[end]: ../../../Silmaril/SSA/KrishnaswamiStartedSC/Std/TotClEnd/Thms.lean
[below]: ../../../Silmaril/SSA/KrishnaswamiStartedSC/Std/ClosedBelow/Thms.lean
[inventory]: started-sc-reached.tsv
[map]: ../../../tests/ssa/krishnaswami-started-sc/names.tsv
[client]: ../../../tests/ssa/krishnaswami-started-sc/Client.lean
[audit]: ../../../tests/ssa/krishnaswami-started-sc/Audit.lean
[reach]: ../../../tests/ssa/krishnaswami-started-sc/Reach.lean
