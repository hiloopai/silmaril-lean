# Model preservation across Milawa’s fourth switch

This integration stacks on [#6353][base] at `8332d2668fd209079c69fbb0290bcb69a9e5f8d7`.
The Level 4 checker incorporates [#6375][native4] at
`79de29846c49f087755ec9ade72ecddc752044eb`. The installation and restricted
Level 5 checker come from [#6390][native5] at `9d13174e5a3511fe25d569ed83a6c988195f4835`.
The external source manifests are [#6258][reference] at
`9f5b7fa734930740b46aaa019005708bbdf8888b`, including the two earlier explicit
Level 4 path repairs from [#6137][repairs].

## Ordered model preservation

The driver starts with the proved initial theory and the actual pinned source
headers. Every successful native VERIFY gives a baseline witness at its exact
claim in the live theory. The Level 4 DEFINE refinement uses the prepared
arity, the ordered graph roots, and the shared baseline DEFINE witness bridge.
The witness admission has the identical resulting history. The driver uses
the checked repeated, nonrecursive and well-founded recursive model cases.
[Driver][driver] · [Level 4 theorems][verify4]

Fidelity at 8,098 is a Level 4 VERIFY. The exact header, path and successful
admission supply the fourth receipt. The authorizer checks the original
SWITCH command, 30 pinned admitted definitions, the wrapper gates and the
recorded fidelity formula. It preserves the entire admitted history. The
shared installation combinator transports `HasModel` along that equality.
[Fourth-switch theorem API][switch] · [Policy and command pins][contract]

The fourth omitted-fidelity control starts at 8,097. For the before and after
comparison the driver decodes the exact nullary-lambda appeal once and uses
it under both native checkers in the same post-fidelity theory. The successor
checks a baseline witness in a discarded state. The three earlier switches
and controls stay in the replay. The literal control opens the absent path
at 5,722 from the checked 5,721 history. The repaired replay then reads the two
explicit source-regenerated paths and checks both events. [Inherited literal
and repaired inputs][third]

## In-process range composition

`--model-jobs` selects concurrent checks within fixed-checker spans. The
planner computes proposed histories from the original command headers. It
chooses ranges at 64 records or 8 MiB of referenced proof bytes and keeps
larger individual proof files intact. Every worker executes the same actual
admission and model-profile checks. Its result is indexed by the proposed
entry and carries a proof that model existence transfers to its checked
output. `CheckedRange.append` composes the transfers for successful steps.

The coordinator takes results in command order. Each join compares the
worker's proposed state for full Lean equality with the checked output of the
previous range. The comparison includes ordered arities, axioms, theorems,
raw definition keys and both rule flags. `link_hasModel` takes the resulting
proof of equality and the live `HasModel`. It supplies the model at the end of
that exact checked range. The candidate DEFINE and all fidelity admissions,
controls and switches run on the live ordered path. Native Level 2 also runs
serially, retaining its existing receipts. The workers use the fixed mode
selected by the live installation. The Level 1 workers stop before the pinned
candidate DEFINE and reject any switch receipt inside an ordinary range.
The literal check at 5,722 is between joined spans.

The run reads proof bytes and command headers from the hash-verified staging
area. Projected entries, transfers and live models stay in the executable.
The output fingerprints are diagnostics. A range failure returns its checked
prefix after linking and identifies the first failed command in order.
[Range structure and composition][range] · [Join theorem][join]

## Coverage and reproduction

Native Level 4 handles **33 of 34** source methods with the Level 3 fallback.
The cutoff method still fails closed. The two conditional rewrite traces and
the inverse formula compiler are the three additions from #6375. Native Level 5
implements **20 of 25** new methods with the Level 4 fallback. Post-switch
coverage is the isolated nullary-lambda control. The native theorem is relative
to the admitted object theory. Source evaluator equivalence, direct-witness
completeness and historical corpus identity remain open. [Level 4 coverage][coverage4] ·
[Level 5 coverage][contract]

Generate external `milawa`, `audit4` and `audit5` inputs with the pinned
reference guides. Then build the opt-in executables and run the checker.
[Level 4 source generation][repairs] · [Level 5 source generation][reference]

```sh
lake --no-cache --no-ansi --fail-fast build --wfail SilmarilMilawa milawa-admission milawa-model-prefix
for test in tests/milawa/*.lean; do
  lake --no-cache env lean -DautoImplicit=false -DwarningAsError=true "$test" || exit
done
printf 'import ModelPrefix\n#print axioms main\n' | \
  lake --no-cache env lean -DautoImplicit=false -DwarningAsError=true --stdin
python3 -I tests/milawa/check_reconstruction.py
bash scripts/check-layout.sh
python3 -I tools/milawa/check_level5.py "$milawa" "$audit4" "$audit5"
(
  ulimit -c 0
  ulimit -v 134217728
  /usr/bin/time -v timeout --signal=TERM --kill-after=15s 90m \
    python3 -I tools/milawa/replay.py --reconstructed "$milawa" \
    --level4-audit "$audit4" --level5-audit "$audit5" \
    --model-reconstruction --model-jobs 8 --fourth-switch
)
```

[base]: https://github.com/hiloopai/silmaril-lean/pull/6353
[native4]: https://github.com/hiloopai/silmaril-lean/pull/6375
[native5]: https://github.com/hiloopai/silmaril-lean/pull/6390
[reference]: https://github.com/hiloopai/silmaril-lean/blob/9f5b7fa734930740b46aaa019005708bbdf8888b/docs/projects/milawa-level5-switch.md
[repairs]: https://github.com/hiloopai/silmaril-lean/blob/f883fd8e16b011524e6e91ab3aee3a1c7a7d15f6/docs/projects/milawa-level4-switch.md
[driver]: ../../tools/milawa/ModelPrefix.lean
[verify4]: ../../opt-in/milawa/Silmaril/Logic/Milawa/ThirdSwitch/Thms.lean
[switch]: ../../opt-in/milawa/Silmaril/Logic/Milawa/FourthSwitch/Thms.lean
[contract]: milawa-lean-fourth-switch.md
[third]: milawa-modeled-third-switch.md
[range]: ../../opt-in/milawa/Silmaril/Logic/Milawa/Admission/Range/Defs.lean
[join]: ../../opt-in/milawa/Silmaril/Logic/Milawa/Admission/Range/Thms.lean
[coverage4]: milawa-lean-level5-fidelity.md
