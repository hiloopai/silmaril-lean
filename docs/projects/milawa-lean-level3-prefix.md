# Lean replay after Milawa’s first switch

The opt-in replay extends the native first-switch integration from
[#5906 at `1fb2e320`][lean-parent] with the reconstructed Level 3 events
from [#5891 at `15c400b3`][reference]. It checks the source seed and every
source command through the selected event. Event 4,612 installs the Level
2 witness-producing checker. Events 4,613 through 5,657 are checked by
that checker. The last supported command is the original Level 3 fidelity
VERIFY. [First-switch implementation](milawa-checked-first-switch.md)

## Reproduce

Use the pinned Lean toolchain and a local ACL2 tree generated according
to the reference instructions. The Python wrapper verifies both pinned
reference manifests, the stage indexes, the two pinned first-switch
streams, and each proof file in the selected history. It preserves
the original proof-path fields and gives each proof file a fresh
reader-label scope. The joined stream through 5,657 has SHA-256
`ad1e7fd7cab686422f94ded79a95e0812bdf02c3ffc76a2e3dbf3f98dbc41009`.
[Source and manifest pins](../../tools/milawa/sources.json)

```sh
lake --no-cache build --wfail SilmarilMilawa milawa-admission
lake env lean -DautoImplicit=false -DwarningAsError=true tests/milawa/FirstSwitch.lean

milawa=/path/to/books/projects/milawa
python3 -I tools/milawa/replay.py --reconstructed "$milawa" --through 350
LC_ALL=C /usr/bin/time -v timeout --kill-after=8s 3h \
  python3 -I tools/milawa/replay.py --reconstructed "$milawa" --level3-through 4619
```

`--level3-through` accepts an event number from 4,613 to 5,657. The replay
starts at event 1 each time. It obtains the Level 2 checker from the existing
first-switch authorization, then carries the live admitted state forward.
The optional `--kernel`, `--manifest` and `--level3-manifest` arguments
supply local files with the same pinned hashes. On success, the tool writes a
receipt for the final theory. The receipt and its fingerprints are outputs.
[Existing receipt format](milawa.md#sequential-level-1-admission)

The parent measured about 1h 56m and 6.04 GiB maximum RSS through event
4,611 on one CPU. A larger suffix target needs additional time. The 350-event
run exercises the pre-switch path. The recursive DEFINE regression checks a
Level 2 termination appeal, reversed obligation order and missing proof
evidence in an authored context. [Parent resource measurements](milawa.md) ·
[Admission controls](../../tests/milawa/FirstSwitch.lean)

## Ordered obligations

The reference adds 815 VERIFYs, 230 DEFINEs and one SWITCH. It contains
20 termination appeals in nine DEFINEs and zero SKOLEMs. The source proof
files use 12 Level 1 and 18 Level 2 method tags. The earliest new VERIFY
is `BUST-UP-LOGIC.FUNCTION-ARGS-EXPENSIVE` at 4,613. The first new DEFINE
is `BUILD.MODUS-PONENS-LIST` at 4,619. Its two original proof roots are
ordered as the ordinal measure and the recursive progress claim.
[Upstream bootstrap books][books]

| Event | Command SHA-256 with trailing LF | Proof SHA-256 |
| ---: | --- | --- |
| 4,613 | `1bc83bc27ccf41e787390aa7267be307716ecaa36114eaececceea994b25ec05` | `590a9d20f7f125f39f51ac4c52e528cd4714d6f113c29a22a25da1c154314d39` |
| 4,619 | `c3b6c72cd5099dfdbdd93b2db1eef3286a0c44ffd68ff4d12b0c0f01752f73a2` | `194289b391d732b8cfb81af542ebd60819270b354356bbbef2cc4a208a35d4ec` |
| 5,657 | `18b36f1e3f9c2c146abc9e539e5259f60ea6529700ece3b72444815604118c15` | `cea8e5f648c499940be7ab8020e162b14f8beeddaf7e4e9ac99cb95007483dab` |

VERIFY checks the announced raw conclusion, the decoded formula and a
same-conclusion witness that passes the fixed Level 1 checker. DEFINE
uses the same Level 2 witness path for every termination appeal in order.
The obligations use the prior axioms and theorems with the proposed
arity in scope. The new equation is installed after checking all roots.
SKOLEM has no proof list and retains the existing prior-arity and
witness-body rules. [Standalone admission][upstream-admission]

`level2_verify_derivable` and `level2_define_derivable` connect these
successful admissions to baseline derivability in their respective
contexts. Semantic validity is relative to a model of the prior context
with compatible primitive evaluation and well-founded ordinals when
those rules are enabled. The validity of an admitted defining equation
or Skolem axiom also requires an interpretation that realizes the
operation or witness. [Admission and soundness theorems](../../opt-in/milawa/Silmaril/Logic/Milawa/Admission/Thms.lean) ·
[Level 2 derivability theorems](../../opt-in/milawa/Silmaril/Logic/Milawa/FirstSwitch/Thms.lean)

## Measured replay

The warnings-strict opt-in build, admission controls and 233 Level 2
differential cases passed. The sequential 350-event smoke took 14.35s with
1,165,268 KiB maximum RSS. A 12-minute sequential attempt toward 4,619
finished 2,432 records before the wall guard.

A separate native check checked every record from the seed in ranges.
Each successful range's output was compared structurally with the candidate
input of the next range. Candidate contexts were projections of prior
headers until their predecessors were checked. The check kept the wrapper
DEFINE, first fidelity VERIFY and first SWITCH in one range so the original
receipts were formed and used together. The joined ranges reached 4,656.
The same live checker then reached 4,675 in the next range, for 54 post-switch
VERIFYs and nine DEFINEs with ten termination roots.

The first unfinished record was 4,676
`FORCING-LOGIC.PROOFP-OF-BUILD.GENERIC-SUBSET-STEP`. Its command SHA-256 is
`bfde02996108e85c7491401b16117ce4650c06311828734c2bae2fb11dd9a999`.
The proof SHA-256 is
`e1ab415a2ae7ea1f3e91830a3540131a1ef88acaa414b54b3b4e6d8b7162af94`.
The range reached its 33-minute wall guard with sampled RSS of 6.27 GiB.
An isolated diagnostic decoded the appeal and produced a candidate
witness. The independent baseline check was still running at its
240-second guard. The isolated 5,657 fidelity appeal passed with a
checked Level 1 witness under explicitly untrusted prior assumptions.
Ordered coverage ends at 4,675.

[lean-parent]: https://github.com/hiloopai/silmaril-lean/pull/5906
[reference]: https://github.com/hiloopai/silmaril-lean/blob/15c400b3647399a62023bb346926e91c0b171811/docs/projects/milawa-level3-switch.md
[books]: https://github.com/acl2/acl2/tree/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level3
[upstream-admission]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa.lsp#L1759-L1838
