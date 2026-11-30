# Modeled replay through Level 6 fidelity

This replay targets `VERIFY INSTALL-NEW-PROOFP-LEVEL6.PROOFP` at event
8,556, with Level 5 active. The executable boundary excludes the
`SWITCH LEVEL6.PROOFP` at 8,557. All 25 added Level 5 methods are enabled.
Level 4 handles 33 of 34 source methods and still rejects
`CLAUSE.LIMSPLIT-CUTOFF-BLDR-NICE`. [Level 5 coverage][native5] ·
[Inherited cutoff][cutoff]

| Input | Pinned commit |
| --- | --- |
| Modeled fourth-switch driver [#6435][base] | `c9709e465f65ed2a662d8ff3d13d3f4b7d93951d` |
| Native Level 5 additions [#6427][native5] | `43a6191b8c8d0f33576ad6c9cfbb8668c491d561` |
| Checked symbolic recipes and exact fact cache [#6447][scaling] | `26b53324cb5b3c81b03bd157d032e42962cd94ac` |
| Standalone source reconstruction [#6402][reference] | `4094f3f1e83b742565f24513033d95121b9467f4` |

## Exact live checks

The driver starts from the proved initial interpretation. For each range,
a worker checks the original files against a proposed entry and composes
erased model transfers from its successful events. At the join, the driver
requires full structural equality with the live entry, including the ordered
arity, axiom, theorem and protected-definition tables and both rule flags.
The fixed checker mode comes from the serial authorized installation.
Checker receipts stay on that serial path, as do all installation controls.
The live interpretation existence result propagates into each checked range.
Receipts and SHA-256 fingerprints serve as observations of the run.
[Range proof][range] · [Driver][driver] · [Inherited controls][earlier]

On Level 5 VERIFY, the native checker requires the exact raw conclusion,
a well-formed statement, wrapper hypotheses and a graph with one matching
root. Its refinement constructs a baseline derivation in the same context
and proves baseline admission has the same successor. Level 5 DEFINE checks
the ordered obligation list in the prepared signature against the actual
prior axioms and theorems. `restricted_define_refines` reconstructs the
baseline admission of that same event and successor, with an appeal list
whose conclusions preserve the required order. The modeled driver then
uses the applicable repeated, nonrecursive or recursive admission theorem.
The exact 8,556 header and path are checked separately after joining all
ranges through 8,555. [Native refinements][refinement] · [DEFINE admission][define]

The symbolic catalog lifts each certified recipe to the original primitive
checker under the concrete bindings and the checked prior premises. The
per-graph fact map holds evidence of the original check for the exact fact
kind and formula, indexed by the same context and arity predicate. Its hash
lookup still uses structural equality. These checks feed the ordered graph
root derivability theorem used by the live VERIFY and DEFINE refinements.
[Scaling proof and profile][scalingdoc]

## Provenance and reproduction

Use the pinned reference guide to generate the proof bytes and audit the
earlier prefixes and Level 6 export. The inherited literal path at 5,722
fails in the live 5,721 context. The authorized replay then uses the same
two explicit proof-path repairs at 5,722 and 5,723.
[Level 6 generation][reference] · [Repair provenance][repairs]

| Pinned bytes | SHA-256 |
| --- | --- |
| Cumulative literal stream through 8,557 | `5bdb226cba8ddec90c3356eb24de5c27888ce2f306b1d2b8ac840dbdbdf0dc58` |
| Cumulative repaired stream through 8,557 | `755dddaaea76925be60e9f2e1d3f3b5d73fe524022e78a0d329ecd79ce6f462d` |
| Cumulative source manifest | `8df3337cb2109b1b879896f4a2c0c1731258ee057db2b8fc13eafebf692c0135` |
| 8,556 VERIFY command, including LF | `47a6e63cb2840e94413013ee69ce8c6ef34a0b705aefb9a681e77edf417cb9d9` |
| `Proofs/level6/thm-install-new-proofp-level6.proofp.proof` | `2c5e7529e33dfcce4a6dfb7e48bacd92cfc0f3e3874422734b9ba3df21bb2fcf` |

Set `milawa` to the pinned ACL2 source tree's Milawa directory and
`audit4`, `audit5`, and `audit6` to the local audited outputs. The replay
wrapper verifies command and proof bytes before invoking the Lean driver.

```sh
lake --no-cache --no-ansi --fail-fast build --wfail SilmarilMilawa milawa-admission milawa-model-prefix
for test in tests/milawa/*.lean; do
  lake --no-cache env lean -DautoImplicit=false -DwarningAsError=true "$test" || exit
done
printf 'import ModelPrefix\n#print axioms main\n' | \
  lake --no-cache env lean -DautoImplicit=false -DwarningAsError=true --stdin
python3 -I tests/milawa/check_reconstruction.py
bash scripts/check-layout.sh
python3 -I tools/milawa/check_level2.py --milawa-dir "$milawa"
python3 -I tools/milawa/check_level3.py "$milawa"
python3 -I tools/milawa/check_level4.py "$milawa" "$audit4"
python3 -I tools/milawa/check_level5.py "$milawa" "$audit4" "$audit5"
(
  ulimit -c 0
  ulimit -v 100663296
  /usr/bin/time -v timeout --signal=TERM --kill-after=15s 90m \
    python3 -I tools/milawa/replay.py --reconstructed "$milawa" \
    --level4-audit "$audit4" --level5-audit "$audit5" --level6-audit "$audit6" \
    --model-reconstruction --model-jobs 6 --level6-through 8556
)
```

The two largest new proof files, 8,305 and 8,308, run serially after all
workers in the preceding span complete. The pinned independent native
profiles peaked at 5,205,504 and 15,013,344 KiB respectively, with roughly
19 GiB virtual size for 8,308. The measured command uses six workers for
the ordinary spans, a 96 GiB address-space limit and a 90-minute wall
guard. [Independent profiles and hashes][scalingdoc]

The result concerns native graph checking and model preservation in the
Milawa object theory. Source evaluator equivalence and historical corpus
identity are open. The linked standalone run reported an SBCL image-save
fault after accepting 8,099, before the Level 6 standalone suffix.
[Standalone status][standalone]

[base]: https://github.com/hiloopai/silmaril-lean/pull/6435
[native5]: https://github.com/hiloopai/silmaril-lean/pull/6427
[scaling]: https://github.com/hiloopai/silmaril-lean/pull/6447
[reference]: https://github.com/hiloopai/silmaril-lean/blob/4094f3f1e83b742565f24513033d95121b9467f4/docs/projects/milawa-level6-switch.md
[repairs]: https://github.com/hiloopai/silmaril-lean/blob/f883fd8e16b011524e6e91ab3aee3a1c7a7d15f6/docs/projects/milawa-level4-switch.md
[standalone]: https://github.com/hiloopai/silmaril-lean/pull/6402
[cutoff]: milawa-lean-level5-fidelity.md
[earlier]: milawa-modeled-fourth-switch.md
[scalingdoc]: milawa-lean-level6-scaling.md
[range]: ../../opt-in/milawa/Silmaril/Logic/Milawa/Admission/Range/Thms.lean
[driver]: ../../tools/milawa/ModelPrefix.lean
[refinement]: ../../opt-in/milawa/Silmaril/Logic/Milawa/FourthSwitch/Thms.lean
[define]: ../../opt-in/milawa/Silmaril/Logic/Milawa/Admission/Thms.lean
