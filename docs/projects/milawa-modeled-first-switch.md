# Model preservation across Milawa’s first switch

The integration combines [#6251][modeled-parent] at
`b745fa3c730f78731af09aea6b619bd818646348` and [#6201][graph-parent] at
`e2436dec54b336f8442a02babe8445603e900577`. Their shared admission ancestor
is [#5834][admission-parent] at `7cab2e4e5871935d6520f0df8ec375fbb3657d03`.
The overlapping reader and admission interfaces retain both the indexed baseline
checker and native Level 2 graphs. Both use the proved first-match arity index.

## Model invariant

The driver starts with the proved initial theory and carries a
`FirstSwitch.State` with an erased proof of `state.history.HasModel`.
`State.admitPredecessorWith` receives an indexed admission result whose proof
identifies the exact baseline transition. This single transition supplies both
the admitted history and the evidence for the raw wrapper DEFINE and fidelity
VERIFY receipts. The predecessor retains the original raw conclusion guard.
The exact source switch uses the pinned delegate-body guard and
`FirstSwitch.State.switch`. `switch_hasModel` transports model existence along
the history equality from `switch_authorized`.
[Predecessor receipts and switch policy][switch-defs] · [Driver][driver]

Native graph admission uses a fresh graph and the live context for each source
proof file. A successful graph VERIFY gives a baseline appeal of the same
announced conclusion and the same successor history. The proof then uses
baseline soundness under the unchanged prior interpretation. A successful graph
DEFINE gives checked baseline witnesses for exactly the ordered claims in the
prepared context. `DefineEvent.admitWith_witness` replaces only the proof list
and proves equality with the actual graph-admitted state, including its old
theory, proposed arity and protected definition key.

The DEFINE extension retains the prior model when the exact equation is already
an axiom. Fresh nonrecursive declarations use the conservative extension, and
fresh recursive declarations use the checked source call map and termination
proofs to construct the well-founded interpretation. Each still has to pass the
source shape, arity and ordered proof guards. SKOLEM uses its prior-language
witness extension. The subtype returned by each modeled step contains the
actual admitted state. Baseline graph witnesses, well-founded interpretations,
and model existence appear only in proof fields and are erased from the driver.
[Graph bridge theorems][switch-thms] · [Ordered witness replacement][admission-thms]

The compositional result is model preservation for native graph admissions.
Agreement between the interpreted source function `LEVEL2.FLAG-PROOFP` and
native Level 2 acceptance on arbitrary object arguments remains a separate
correspondence theorem. `candidate_agreement_of_flag` exposes the missing
input-wise flag equivalence and completeness of witness production for direct
acceptance. The next checker replacement is outside this driver’s first-switch
policy. [Evaluator correspondence statement][switch-thms]

The [second-switch integration](milawa-modeled-second-switch.md) continues this
stream with the pinned Level 3 authorization and restricted successor.

## Verified ordered run

The hash-verified replay started at event 1 and accepted the exact fidelity
VERIFY at 4,611 and `SWITCH LEVEL2.PROOFP` at 4,612. The fidelity-omission
control blocked the switch. The same COMMUTE-OR appeal failed before it and
passed the native graph check afterward.

All 64 selected successor records through 4,676 passed with Level 2 active.
They include 55 VERIFYs and nine DEFINEs, five of them recursive, with ten
ordered termination roots. The final history has 446 arities, 486 axioms, and
4,238 distinct theorems. The run exited 0 in 37:36.73 and reached 6,505,620 KiB
maximum RSS, including input hash verification and staging. Its 4,674 proof
files total 1,787,863,286 bytes. The ordered source commands hash to
`e9f0895e6809424374943699c75c87ec05fc00e86ec81e6757571b8ed7c90db5`.

| Event | Command SHA-256 | Proof SHA-256 |
| --- | --- | --- |
| 4611 VERIFY `INSTALL-NEW-PROOFP-LEVEL2.PROOFP` | `69809fd2e0ca8101e829e83ed44fb0a3aec93e3a886607cbf95adea3631f6c6c` | `94113ba55a2b4af07445de8c2e53e3f1a2ee082e5a16cb7fa9d0ea4899215448` |
| 4612 SWITCH `LEVEL2.PROOFP` | `e7d11ce8d25bb331f83255971fc05f1da29b7dd1255fe0dcede207de1d8783dd` | — |
| 4619 DEFINE `BUILD.MODUS-PONENS-LIST` | `c3b6c72cd5099dfdbdd93b2db1eef3286a0c44ffd68ff4d12b0c0f01752f73a2` | `194289b391d732b8cfb81af542ebd60819270b354356bbbef2cc4a208a35d4ec` |
| 4676 VERIFY `FORCING-LOGIC.PROOFP-OF-BUILD.GENERIC-SUBSET-STEP` | `bfde02996108e85c7491401b16117ce4650c06311828734c2bae2fb11dd9a999` | `e1ab415a2ae7ea1f3e91830a3540131a1ef88acaa414b54b3b4e6d8b7162af94` |

The history digest is
`d228577de8bc1bc7bd5c51c77623878539d74704017442794561050da7863be2`.
The theorem-table digest is
`87227567c545934aba5c07058789aa55b95b425fb5dac67a913a22dfe253326d`.

## Reproduce the original history

Use the [pinned first-switch reconstruction][first-reconstruction] and the
[pinned Level 3 reconstruction][level3-reconstruction] to generate source
files in scratch. The replay wrapper verifies the kernel, manifests, stage
indexes, first-switch control streams and each external proof. Each file has an
independent reader-label scope. Replay starts at the initial seed on every run.
The final receipt is an output of the checked history.

```sh
lake --no-cache --no-ansi --fail-fast build --wfail SilmarilMilawa milawa-model-prefix milawa-admission
lake --no-cache env lean -DautoImplicit=false -DwarningAsError=true tests/milawa/FirstSwitch.lean
python3 -I tests/milawa/check_reconstruction.py

milawa=/path/to/books/projects/milawa
/usr/bin/time -v timeout --signal=TERM --kill-after=15s 65m \
  python3 -I tools/milawa/replay.py --reconstructed "$milawa" \
  --model-reconstruction --level3-through 4676
```

Use `--first-switch` in place of `--level3-through 4676` to stop exactly at
4,612. The omission control attempts the same switch from the live checked
prefix at 4,610. The predecessor rejects the same authored COMMUTE-OR proof
that the successor checks using its graph. The control’s resulting history is
discarded before reading the original suffix.
[First-switch control pins][controls] · [Source digest pins][pins]

[modeled-parent]: https://github.com/hiloopai/silmaril-lean/pull/6251
[graph-parent]: https://github.com/hiloopai/silmaril-lean/blob/e2436dec54b336f8442a02babe8445603e900577/docs/projects/milawa-level2-proof-graph.md
[admission-parent]: https://github.com/hiloopai/silmaril-lean/pull/5834
[first-reconstruction]: https://github.com/hiloopai/silmaril-lean/blob/150ddd042934663a7f4b5ef5f190686e10545e13/docs/projects/milawa-first-switch.md
[level3-reconstruction]: https://github.com/hiloopai/silmaril-lean/blob/15c400b3647399a62023bb346926e91c0b171811/docs/projects/milawa-level3-switch.md
[switch-defs]: ../../opt-in/milawa/Silmaril/Logic/Milawa/FirstSwitch/Defs.lean
[switch-thms]: ../../opt-in/milawa/Silmaril/Logic/Milawa/FirstSwitch/Thms.lean
[admission-thms]: ../../opt-in/milawa/Silmaril/Logic/Milawa/Admission/Thms.lean
[driver]: ../../tools/milawa/ModelPrefix.lean
[controls]: ../../tools/milawa/first_switch.py
[pins]: ../../tools/milawa/sources.json
