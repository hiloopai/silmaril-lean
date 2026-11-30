# Model preservation across Milawa’s second switch

The driver extends [#6288][modeled-parent] at
`925e93c05dc06c25bb388fca4315160d5efbb653` with the pinned authorization and
restricted Level 3 implementation from [#6209][second-parent] at
`f6d3a91ba7dfb0d197aa66b095eb82b90f1bc532`. Their checker ancestry includes
[#6201][graph-parent] at `e2436dec54b336f8442a02babe8445603e900577`. The cherry-pick
reconciles the standalone and modeled commands in the two launcher files.

## Model composition

The driver starts at the proved initial model and checks each indexed or graph
admission against its live history. The first switch uses the existing
predecessor receipts and authorization. The second-stage Level 2 loop checks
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

## Reproduction

Generate the [pinned reconstruction][reconstruction] in scratch. The wrapper
verifies the kernel, both manifests, stage indexes, each needed proof file,
and the pinned positive and fidelity-omission streams for both switches. Each
proof file opens in a fresh reader-label scope. The model proof starts at event
1 and follows the exact transitions. The final receipt is a write-only
diagnostic.

```sh
lake --no-cache --no-ansi --fail-fast build --wfail SilmarilMilawa milawa-model-prefix milawa-admission
lake --no-cache env lean -DautoImplicit=false -DwarningAsError=true tests/milawa/SecondSwitch.lean
python3 -I tests/milawa/check_reconstruction.py

milawa=/path/to/books/projects/milawa
/usr/bin/time -v timeout --signal=TERM --kill-after=15s 70m \
  python3 -I tools/milawa/replay.py --reconstructed "$milawa" \
  --model-reconstruction --second-switch
```

[modeled-parent]: https://github.com/hiloopai/silmaril-lean/pull/6288
[second-parent]: https://github.com/hiloopai/silmaril-lean/pull/6209
[graph-parent]: https://github.com/hiloopai/silmaril-lean/pull/6201
[reconstruction]: https://github.com/hiloopai/silmaril-lean/blob/15c400b3647399a62023bb346926e91c0b171811/docs/projects/milawa-level3-switch.md
[source]: https://github.com/hiloopai/silmaril-lean/blob/f6d3a91ba7dfb0d197aa66b095eb82b90f1bc532/docs/projects/milawa-lean-second-switch.md
[driver]: ../../tools/milawa/ModelPrefix.lean
[switch-thms]: ../../opt-in/milawa/Silmaril/Logic/Milawa/SecondSwitch/Thms.lean
[admission-thms]: ../../opt-in/milawa/Silmaril/Logic/Milawa/Admission/Thms.lean
[level3-thms]: ../../opt-in/milawa/Silmaril/Logic/Milawa/Level3/Thms.lean
