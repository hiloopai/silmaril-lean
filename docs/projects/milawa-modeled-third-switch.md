# Model preservation across Milawa’s third switch

This integration starts with [#6331][modeled-parent] at
`e70ede1a9b173a07c19afbff5fd66c6eacb457ce`. It brings in the full native Level 3
checker from [#6223][level3-parent] at `a838e5d1860f4c0c32001d8a3433a752b9880466`
and the third-switch authorization and restricted Level 4 checker from
[#6241][level4-parent] at `df10540b50721bd0aaf6219a2d4c23746eb95662`. Replay uses
the separately audited literal and repaired reconstruction from
[#6137][reference] at `f883fd8e16b011524e6e91ab3aee3a1c7a7d15f6`.

## Model composition

The driver checks the decoded initial theory against the proved seed and keeps
`HasModel` erased throughout the ordered replay. Every accepted native VERIFY
provides a baseline witness for the exact announced formula and theorem-table
transition. Level 2 and Level 3 DEFINE use the shared
`DefineEvent.admitWith_derivable` bridge. The bridge builds an ordered list of
baseline witnesses from derivability in the prepared context, including the
proposed arity. Baseline admission returns the identical successor state. The
model update uses the same repeated, fresh nonrecursive and well-founded
recursive extensions as the prior driver. [Driver][driver] ·
[Ordered witness bridge][admission] · [Level 3 refinement][second]

The original fidelity VERIFY at 6,822 supplies the checked Level 3 receipt.
`verifyFidelity_refines` identifies the same live successor history, and the
third `install_authorized` theorem preserves it after the original SWITCH at
6,823. Installation checks the exact command, all 45 pinned definition
registry entries, the wrapper gate, the fidelity theorem and its checked
receipt. The common switch combinator transports `HasModel` by that history
equality. [Third-switch theorem API][third] · [Source and policy pins][policy]

The native Level 4 successor implements 30 of the 34 pinned dispatcher
branches and uses the Level 3 fallback. The four unsupported methods remain
fail-closed. The verified model invariant uses native graph derivability
and baseline validity. Source evaluator equivalence, direct-witness
completeness and historical corpus identity remain open. [Coverage][policy]

## Literal failure and reconstructed inputs

The wrapper verifies both complete stream digests and the source manifests
before replay. With the published audit output, it verifies the cumulative
manifest and extracts Level 4 rows, then checks their stage manifest digest.
The first 5,721 records agree. The literal stream then refers to
the absent `Proofs/level4/admit-definition-of-not.proofs` at 5,722. At the live
common prefix, the driver tries to open that exact path and requires the
missing-file error. The second absent literal path is
`Proofs/level4/thm-definition-of-not.proof` at 5,723. This is another audit
absence, after the literal replay has already stopped.

The repaired stream changes exactly those two path arguments to
`Proofs/level4-reconstructed/`. These files are regenerated in the pinned
source context. Both repaired records are checked in order, including the empty
termination list for the repeated DEFINE and the reconstructed Level 3 appeal
for its VERIFY. Later `equal-by-args` outputs have their literal paths. Each
proof file is opened in its own reader-label scope. [Independent source prefix,
proof provenance and standalone verdicts][reference]

| Record | Command SHA-256 including LF | External proof SHA-256 |
| --- | --- | --- |
| 5,659 `DEFINE BUILD.REFLEXIVITY-LIST` | `bdac56878897f40384ea04ef1444fe55c312faf879c4445709e2836b0990ed49` | `04f9549955926feb4973cf1da06621b88379dcd17579192c1972e14bc82577ce` |
| 5,722 literal DEFINE | `e5151677a49aff99b37e85443738fb8de20d2eb282fdeb5cf678d0c039f62e5f` | Missing |
| 5,722 repaired DEFINE | `34fc782ee201e0372aa773e988b31869e812194c607062d8f0450b689d5c93a9` | `2e38e77b22c314a449e91fafed92a43826ac6aa403ae6a8acb6cf58239fbaf5d` |
| 5,723 repaired VERIFY | `207f377bbd26c7a2aed5a8103f6428aab50434578c360a0d21b6525c0216a143` | `39e9d1549d3500d956c86773316b7fb3112bb2a686ae949ddb37766e460d5abd` |
| 6,822 `VERIFY INSTALL-NEW-PROOFP-LEVEL4.PROOFP` | `f9fc9856612d34b0650ba8777f718ed3f39b50fe32e2e56205340e2897b97960` | `8fd467bfceb6b2ec340f162b4bb34868568228616b6670e2e450b2a6c1cf8eaa` |
| 6,823 `SWITCH LEVEL4.PROOFP` | `d014e5f5c40bad29f0e40adeed6f36b248c8abd173d1b12a9242a2282650572d` | — |

At the live 6,821 state, the omitted-fidelity control requires the precise
missing-receipt rejection. After admitting 6,822, the Level 3 predecessor and
the installed Level 4 successor check the same decoded
`CLAUSE.STANDARDIZE-NEGATIVE-TERM-BLDR` appeal with the same admitted theory.
The successful Level 4 control is discarded. The driver retains the earlier
omission, COMMUTE-OR and REFLEXIVITY controls at their original boundaries.
[Control stream pins][policy]

## Measured replay

One unified run from the proved seed accepted all **6,823 records** in the
pinned repaired stream and exited 0. It accepted the original SKOLEM at
3,310 and the first two fidelity VERIFYs and switches. With Level 3 active,
it checked all **994 VERIFYs and 170 DEFINEs** from 5,659 through 6,822.
The DEFINEs included 128 fresh nonrecursive extensions, 41 well-founded
recursive extensions with 90 ordered termination roots, and the repeated
`DEFINITION-OF-NOT`. The recursive Level 4 flag checker at 6,784 had four
ordered roots.

The literal control reported the missing proof at 5,722. The repaired DEFINE
and VERIFY at 5,722 and 5,723 then passed in order. Each of the three omitted
fidelity controls returned its expected rejection. Each same-appeal control
failed under its predecessor and passed under its successor. For the third
control, both checkers used the theory after fidelity VERIFY 6,822. The last
recorded event is `SWITCH LEVEL4.PROOFP` at 6,823. The Level 4 control ran in a
discarded state. [Pinned third-switch policy and controls][policy]

The run took **1 h 33 min 39 s** at **6,746,268 KiB** maximum RSS on
Debian 13 x86-64 with Lean `nightly-2026-11-05`. It includes verification of
2,919,194 command bytes and 6,819 original-path or reconstructed proof files
totaling 2,259,135,014 bytes, staging, Lake and native replay. The five-second
native sampler put the second switch at about 45 min 15 s, event 6,529 at
about 260 s of proof checking and event 6,695 at about 235 s. These durations
use the last flushed event and include decoding and checking. The earlier
default-thread launch hit the address-space guard during startup, before any
event was checked. The one-worker run completed under the 120-minute wall
guard and 16 GiB address-space guard.

The final modeled history has 836 arities, 876 axioms and 5,991 distinct
theorem formulas.

| Receipt | SHA-256 |
| --- | --- |
| Literal stream | `1f4d4a03f1bb323d2a29c511d739ecf14f3c0e638f1771b2a35b74c8f83372e5` |
| Repaired stream | `32b28e2a129dccc56d27044e0eae7979203f5b6e8baeb5025c105e1f1de85b35` |
| Ordered history (`milawa-level1-state-v1`) | `c1357398722d53d73b5ca29812871a526c2d724a2ebbb11af8b017e4b2589836` |
| Ordered theorem table (`milawa-level1-theorems-v1`) | `a27dbbca744dd9a989b2069c5f3e695143d2995cfe9dc06c585032ba9aca7c5a` |

## Regression checks

The warnings-strict build, all 13 Lean test roots, reconstruction fixtures and
layout lint passed. The original two appeals and the modeled 78-event mirror
passed. The standalone suites checked 120 Level 1, 233 Level 2, 397 Level 3,
and 252 supported Level 4 cases, with independent unsupported-method controls.
The axiom audits include the driver and new bridge theorems and found only
`propext`, `Classical.choice` and `Quot.sound`. The six default targets
enumerated the same 37,751 unique modules as the base, with manifest SHA-256
`c765aebf5c1d85ced1251edec1a3f2c7413d392e3cdeafc88e167b1d683ecf97`.
Repository-wide `make check` reached its 12-minute cap during compilation.

## Reproduction

Generate the exact external ACL2 tree and audit with the pinned #6137 recipe.
Build the opt-in executable before timing. The native run starts at the proved
seed and reads no saved intermediate history or model. The written final
fingerprints are diagnostics. The guard leaves time for the previous 45-minute
modeled prefix and the new Level 3 graph workload, which includes two inputs
that took over three minutes each in the pinned range benchmark. The single
Lean worker fits the address-space guard during startup. [Pinned reconstruction
commands][reference] · [Level 3 range measurements][ranges]

```sh
milawa=/path/to/books/projects/milawa
audit=/path/to/level4-audit
lake --no-cache --no-ansi --fail-fast build --wfail SilmarilMilawa milawa-model-prefix milawa-admission
for test in tests/milawa/*.lean; do
  lake --no-cache env lean -DautoImplicit=false -DwarningAsError=true "$test" || exit
done
printf 'import ModelPrefix\n#print axioms main\n' | \
  lake --no-cache env lean -DautoImplicit=false -DwarningAsError=true --stdin
python3 -I tests/milawa/check_reconstruction.py
bash scripts/check-layout.sh
python3 -I tools/milawa/check_level2.py --milawa-dir "$milawa"
python3 -I tools/milawa/check_level3.py "$milawa"
python3 -I tools/milawa/check_level4.py "$milawa" "$audit"
(
  export LEAN_NUM_THREADS=1
  ulimit -c 0
  ulimit -v 16777216
  /usr/bin/time -v timeout --signal=TERM --kill-after=15s 120m \
    python3 -I tools/milawa/replay.py --reconstructed "$milawa" \
    --level4-audit "$audit" --model-reconstruction --third-switch
)
```

[modeled-parent]: https://github.com/hiloopai/silmaril-lean/pull/6331
[level3-parent]: https://github.com/hiloopai/silmaril-lean/pull/6223
[level4-parent]: https://github.com/hiloopai/silmaril-lean/pull/6241
[reference]: https://github.com/hiloopai/silmaril-lean/blob/f883fd8e16b011524e6e91ab3aee3a1c7a7d15f6/docs/projects/milawa-level4-switch.md
[policy]: milawa-lean-third-switch.md
[ranges]: milawa-lean-level4-prefix.md#replay
[driver]: ../../tools/milawa/ModelPrefix.lean
[admission]: ../../opt-in/milawa/Silmaril/Logic/Milawa/Admission/Thms.lean
[second]: ../../opt-in/milawa/Silmaril/Logic/Milawa/SecondSwitch/Thms.lean
[third]: ../../opt-in/milawa/Silmaril/Logic/Milawa/ThirdSwitch/Thms.lean
