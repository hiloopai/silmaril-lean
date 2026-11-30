# Model preservation across Milawa’s second switch

The driver extends [#6288][modeled-parent] at
`925e93c05dc06c25bb388fca4315160d5efbb653` with the pinned authorization and
restricted Level 3 implementation from [#6209][second-parent] at
`f6d3a91ba7dfb0d197aa66b095eb82b90f1bc532`. Their checker ancestry includes
[#6201][graph-parent] at `e2436dec54b336f8442a02babe8445603e900577`. The cherry-pick
reconciles the standalone and modeled commands in the two launcher files.

## Model composition

The driver starts at the proved initial model and checks each indexed or graph
admission against its live history. `HasModel` asserts an interpretation that
satisfies the admitted axioms and theorems and is compatible with the primitive
and ordinal operations. The first switch uses the existing predecessor receipts
and authorization. The Level 2 loop checks
the original DEFINE record pins for the Level 3 wrapper and its delegates
before admitting those definitions. It uses the existing exact ordered
termination-root refinement and conservative DEFINE model extensions.
[First-switch invariant](milawa-modeled-first-switch.md) · [Driver][driver]

At event 5,657, `SecondSwitch.verifyFidelity_refines` connects the exact Level 2
graph admission of the fidelity VERIFY to the same history stored in the
fidelity receipt. At event 5,658, `install_authorized` proves that the exact
switch preserves the admitted history after checking the active predecessor,
pinned bodies, wrapper hypotheses, theorem membership, and checked receipt.
Both switch modes use `installWithModel` to transport the erased model along
the authorized history equality. [Second-switch theorems][switch-thms]

The Level 2 and restricted Level 3 VERIFY proofs share
`Admission.Event.verify_of_derivable`. Each mode supplies a baseline
derivation of the exact announced formula in its own checking context. The
bridge returns the same baseline theorem-table transition, so the preceding
interpretation satisfies the next state by baseline soundness. The Level 3
control uses the exact same decoded REFLEXIVITY appeal on both sides of the
switch. The successful successor control is discarded before writing the
history receipt. [Shared VERIFY proof][admission-thms] · [Level 3 soundness][level3-thms]

The native result covers accepted graph transitions in the recorded theory.
The restricted Level 3 checker implements five source rules with the Level 2
fallback. The interpreted source checker’s agreement with the native checker
on arbitrary object arguments and completeness of witness production for
direct acceptance are separate results. The reference input for this run ends
at the second SWITCH. [Restricted dispatcher and source pins][source]

## Measured original replay

One run from the proved seed accepted all **5,658 original events**. It checked
the original SKOLEM at 3,310, fidelity VERIFY at 4,611, and switch to Level 2
at 4,612. The Level 2 graph checker then admitted all 1,045 events through
5,657, including 815 VERIFYs and 230 DEFINEs. Nine of those DEFINEs constructed
recursive interpretations from 20 ordered termination roots. The last VERIFY
checked `INSTALL-NEW-PROOFP-LEVEL3.PROOFP`. Its receipt authorized the original
`SWITCH LEVEL3.PROOFP` at 5,658. [Original switch and fidelity byte pins][source]

Omitting each fidelity VERIFY blocked its switch. The pinned COMMUTE-OR appeal
failed under Level 1 and passed under Level 2. The pinned REFLEXIVITY appeal
failed under Level 2 and passed under restricted native Level 3. Both successful
controls ran in discarded states, so the final history contains precisely the
original transitions.

The replay exited 0 in **45 min 30.12 s** with **6,507,204 KiB** maximum RSS.
The measurement covers input verification, staging, Lake and native replay on
Debian 13 x86-64 with Lean `nightly-2026-11-05`. The input had 2,083,823 command
bytes and 5,655 original proof files totaling 1,969,792,182 bytes. The final
history had 667 arities, 707 axioms, and 4,998 distinct theorem formulas.

| Receipt | SHA-256 |
| --- | --- |
| Ordered command stream | `1a57eeae63ddbd12de28cc951d8f39112717114a2812e171b405acdb02717f29` |
| Ordered history (`milawa-level1-state-v1`) | `7c5ba39e0dd72feb10cde854d7923be704b5222c7cd171a432b2b0ecfad5dc90` |
| Ordered theorem table (`milawa-level1-theorems-v1`) | `5cd280ec5427f821e07fb812c73a896628fed2489b8776f61845925a93dcc748` |

## Regression checks

The warnings-strict opt-in build, all 12 Lean test roots, the reconstruction
fixtures and layout lint passed. The original two appeals and 78-event modeled
mirror passed. The standalone comparisons covered 120 Level 1 cases, 233
Level 2 cases, 68 Level 3 cases and two unsupported Level 3 controls.
The theorem and driver axiom audits found only `propext`, `Classical.choice`
and `Quot.sound`. The six default Lake targets registered the same 37,751
unique modules as the base, with sorted manifest SHA-256
`c765aebf5c1d85ced1251edec1a3f2c7413d392e3cdeafc88e167b1d683ecf97`.
The repository-wide `make check` reached its 12-minute cap during compilation.
[Level 1 differential recipe](milawa.md#reproduce)

## Reproduction

Generate the pinned reconstruction in scratch. The wrapper
verifies the kernel, both manifests, stage indexes, each needed proof file,
and the pinned positive and fidelity-omission streams for both switches. Each
proof file opens in a fresh reader-label scope. Replay starts with the proved
initial model and follows the exact transitions from event 1. The final receipt
is a write-only diagnostic. [Pinned reconstruction][reconstruction] ·
[Source and manifest pins][pins]

```sh
lake --no-cache --no-ansi --fail-fast build --wfail SilmarilMilawa milawa-model-prefix milawa-admission
for test in tests/milawa/*.lean; do
  lake --no-cache env lean -DautoImplicit=false -DwarningAsError=true "$test" || exit
done
printf 'import ModelPrefix\n#print axioms main\n' | \
  lake --no-cache env lean -DautoImplicit=false -DwarningAsError=true --stdin
python3 -I tests/milawa/check_reconstruction.py
bash scripts/check-layout.sh

milawa=/path/to/books/projects/milawa
python3 -I tools/milawa/replay.py --kernel "$milawa/milawa2.lsp"
python3 -I tools/milawa/replay.py --kernel "$milawa/milawa2.lsp" --model-prefix 78
python3 -I tools/milawa/check_level2.py --milawa-dir "$milawa"
python3 -I tools/milawa/check_level3.py "$milawa"
/usr/bin/time -v timeout --signal=TERM --kill-after=15s 70m \
  python3 -I tools/milawa/replay.py --reconstructed "$milawa" \
  --model-reconstruction --second-switch
```

[modeled-parent]: https://github.com/hiloopai/silmaril-lean/pull/6288
[second-parent]: https://github.com/hiloopai/silmaril-lean/pull/6209
[graph-parent]: https://github.com/hiloopai/silmaril-lean/pull/6201
[reconstruction]: https://github.com/hiloopai/silmaril-lean/blob/15c400b3647399a62023bb346926e91c0b171811/docs/projects/milawa-level3-switch.md
[source]: https://github.com/hiloopai/silmaril-lean/blob/f6d3a91ba7dfb0d197aa66b095eb82b90f1bc532/docs/projects/milawa-lean-second-switch.md
[pins]: ../../tools/milawa/sources.json
[driver]: ../../tools/milawa/ModelPrefix.lean
[switch-thms]: ../../opt-in/milawa/Silmaril/Logic/Milawa/SecondSwitch/Thms.lean
[admission-thms]: ../../opt-in/milawa/Silmaril/Logic/Milawa/Admission/Thms.lean
[level3-thms]: ../../opt-in/milawa/Silmaril/Logic/Milawa/Level3/Thms.lean
