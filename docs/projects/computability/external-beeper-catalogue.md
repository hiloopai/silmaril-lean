# External binary beepers

These entries pin public releases independently of wiki membership. For the
snapshot of the bbchallenge wiki and its published literals, see the
[Cryptids catalogue](bbchallenge-cryptids.md).

The upstream table bytes are fetched at Mira-Cult/math revision
`8f62b15deefa2694b1faf40d1be175dc1830e75e`. The packets attribute the
constructions and formalizations to Mira-Cult and retain the licenses of
their dependencies. They expressly grant no new repository-wide or package-wide
license, and GitHub's repository license endpoint returns HTTP 404.
Silmaril keeps the pins, hashes and independently written import code.
The verifier fetches the release files only on explicit invocation. [Public release tree](https://github.com/Mira-Cult/math/tree/8f62b15deefa2694b1faf40d1be175dc1830e75e/turing-machines) ·
[284 attribution](https://github.com/Mira-Cult/math/blob/8f62b15deefa2694b1faf40d1be175dc1830e75e/turing-machines/np-equals-conp/beeper284/ATTRIBUTION.md) ·
[266 attribution](https://github.com/Mira-Cult/math/blob/8f62b15deefa2694b1faf40d1be175dc1830e75e/turing-machines/np-equals-conp/beeper266/ATTRIBUTION.md) ·
[P/NP attribution](https://github.com/Mira-Cult/math/blob/8f62b15deefa2694b1faf40d1be175dc1830e75e/turing-machines/p-equals-np-285/ATTRIBUTION.md)

| Entry | Marked table | State-exit companion | Upstream result |
| --- | --- | --- | --- |
| NP versus coNP, 284 states | 568 instructions, with an event on state 99 reading 1, writing 0, moving L to 1 | 285 states, 570 instructions, with beeps on exit from 1 | Closed Lean theorem for the marked table. The package presents the companion relation as conventional and checks its rows. [Release](https://github.com/Mira-Cult/math/tree/8f62b15deefa2694b1faf40d1be175dc1830e75e/turing-machines/np-equals-conp/beeper284) |
| NP versus coNP, 266 states | 532 instructions, with an event on state 104 reading 1, writing 0, moving L to 1 | 267 states, 534 instructions, with beeps on exit from 1 | Conventional reduction for this pair, with finite replay and source reviews reported upstream. [Release](https://github.com/Mira-Cult/math/tree/8f62b15deefa2694b1faf40d1be175dc1830e75e/turing-machines/np-equals-conp/beeper266) |
| P versus NP, 285 states | 570 instructions, with an event on state 121 reading 1, writing 0, moving L to 1 | 286 states, 572 instructions, with beeps on exit from 1 | Closed Lean endpoints for marked finite events and companion finite visits to state 1. [Release](https://github.com/Mira-Cult/math/tree/8f62b15deefa2694b1faf40d1be175dc1830e75e/turing-machines/p-equals-np-285) |

| Artifact | SHA-256 |
| --- | --- |
| [284 marked `events.tm`](https://github.com/Mira-Cult/math/blob/8f62b15deefa2694b1faf40d1be175dc1830e75e/turing-machines/np-equals-conp/beeper284/events.tm) | `0c924f63d3cdd89f97078aef409010fa868b189466ab186a17e105f81e9279aa` |
| [285 NP/coNP `companion.tm`](https://github.com/Mira-Cult/math/blob/8f62b15deefa2694b1faf40d1be175dc1830e75e/turing-machines/np-equals-conp/beeper284/companion.tm) | `5b2e39f9df0b872c0854273df7f2b7f050fdce525363538dea5c9dfabdcad868` |
| [266 marked `events.tm`](https://github.com/Mira-Cult/math/blob/8f62b15deefa2694b1faf40d1be175dc1830e75e/turing-machines/np-equals-conp/beeper266/events.tm) | `c5b0a16ce6edba5df3372ab9d6290db8d7ca747a6660a9d10f3a9d1fc8e5331c` |
| [267 companion `machine.tm`](https://github.com/Mira-Cult/math/blob/8f62b15deefa2694b1faf40d1be175dc1830e75e/turing-machines/np-equals-conp/beeper266/machine.tm) | `668c5c91d2510aadc0fac6342f80fc3f4d248d6a2fd828d375a45b57e780e712` |
| [285 P/NP `events.tm`](https://github.com/Mira-Cult/math/blob/8f62b15deefa2694b1faf40d1be175dc1830e75e/turing-machines/p-equals-np-285/events.tm) | `1aeafb43c7a9a8f599476ea23bbb5723506d33ca26e5186771fb942a88ad19d7` |
| [286 companion `companion.tm`](https://github.com/Mira-Cult/math/blob/8f62b15deefa2694b1faf40d1be175dc1830e75e/turing-machines/p-equals-np-285/companion.tm) | `12fba54d7e9c51ca6e149ae4103a3753378a7cff7cfb3e66bcda19804bfeb880` |

## Execution and the companion quotient

Each table starts in state 0 at coordinate 0 of a bi-infinite tape
containing only 0. Symbols are 0 and 1, states are consecutive decimal
indices from 0, and there is one total write, L/R move and destination
per state/read pair. The packets have no halting row, external input or
separate output instruction.

In `beeper-events-v1` the LF-terminated row is
`state read write direction target event`, with the last field 0 or 1.
The published companion uses `beeper-v1`, omits the event field, and gives
`#! beep 1` in the header. Its event is an exit from state 1 on either
read symbol. In the marked 284-state table the entire event rule is the
flag on `99 1 0 L 1 1`. Its first event was reproduced with the release's
bounded C++ checker at zero-based index 60,987,213, in state 99 at head
−3817. The upstream step label counts completed transitions before the
marked action. Silmaril numbers attempts from 1, so this is attempt
60,987,214.
[284 interface](https://github.com/Mira-Cult/math/blob/8f62b15deefa2694b1faf40d1be175dc1830e75e/turing-machines/np-equals-conp/beeper284/INTERFACE.md) ·
[284 replay](https://github.com/Mira-Cult/math/blob/8f62b15deefa2694b1faf40d1be175dc1830e75e/turing-machines/np-equals-conp/beeper284/replay.cpp)

For a companion-to-marked map, merge state 1 with state 95, 100 or 117
in the 285-, 267- or 286-state companion respectively. The second
preimage maps to 1, states above it decrease by one, and the other
indices are retained. The check compares every companion transition's
write, move and mapped target to the marked transition. Erasing the
marks gives the ordinary transition quotient. To preserve events, color
a companion transition precisely when its **target** is state 1 before
applying the quotient. This matters because the two preimages of marked
state 1 have different incoming event colors. The check also verifies
surjectivity and the common blank start.

The Lean theorem `External.beep_shift` lifts a successful row check to
all positive attempt indices, matching marked attempt `n+1` to
companion exit attempt `n+2`. Its proof carries the same tape and head
through every step under the map. Entry in the companion takes place at
the same attempt as the marked event. This gives the same eventual-silence
classification with an offset in the cutoff.
[284 quotient data](https://github.com/Mira-Cult/math/blob/8f62b15deefa2694b1faf40d1be175dc1830e75e/turing-machines/np-equals-conp/beeper284/formalization/Shared/Beeping/NPcoNP/Inputs/selected284-event-quotient.json) ·
[P/NP upstream quotient theorem](https://github.com/Mira-Cult/math/blob/8f62b15deefa2694b1faf40d1be175dc1830e75e/turing-machines/p-equals-np-285/formalization/Shared/PNP/Record285/LiteralQuotient.lean)

## Scope of the upstream proofs

- The 284-state endpoint `literal_table_silent_iff_classes` conjoins
  the exact serialized-table parse equality with eventual silence iff
  `ComplexityTheory.NP = ComplexityTheory.coNP`. It has no explicit
  mathematical hypotheses. The blank-start alignment, graph/tape
  refinement, and candidate coverage are discharged upstream. The
  public receipt attributes an incremental build and targeted axiom
  audit to upstream sources at `6108c93565701e64775a3f1cbf9627d35c4c30e3`.
  The reported allowed axioms are `propext`, `Classical.choice`, and
  `Quot.sound`. The marked bytes agree with the embedded text and the
  checked numeric rows. [Endpoint](https://github.com/Mira-Cult/math/blob/8f62b15deefa2694b1faf40d1be175dc1830e75e/turing-machines/np-equals-conp/beeper284/formalization/Shared/Beeping/NPcoNP/Bootstrap284AlignedFromBlank.lean) ·
  [Proof](https://github.com/Mira-Cult/math/blob/8f62b15deefa2694b1faf40d1be175dc1830e75e/turing-machines/np-equals-conp/beeper284/PROOF.md) ·
  [Verification](https://github.com/Mira-Cult/math/blob/8f62b15deefa2694b1faf40d1be175dc1830e75e/turing-machines/np-equals-conp/beeper284/VERIFICATION.md) ·
  [Attribution](https://github.com/Mira-Cult/math/blob/8f62b15deefa2694b1faf40d1be175dc1830e75e/turing-machines/np-equals-conp/beeper284/ATTRIBUTION.md)
- The P/NP packet's `PublicEndpoint.lean` gives two unconditional
  equivalences with `ComplexityTheory.P = ComplexityTheory.NP` and
  prints their axiom inventories. One observes marked events in the
  285-state table. The other observes finite configuration times
  occupying state 1 in the 286-state companion. The formalization at
  `d2352cd63de5840d05dcdc89e78dc9f7052ee32f` uses the pinned canonical
  classes. The upstream receipt reports the same three standard axioms.
  The upstream literal quotient proves the shift for this pair.
  [Endpoints](https://github.com/Mira-Cult/math/blob/8f62b15deefa2694b1faf40d1be175dc1830e75e/turing-machines/p-equals-np-285/formalization/Shared/PNP/Record285/PublicEndpoint.lean) ·
  [Interface](https://github.com/Mira-Cult/math/blob/8f62b15deefa2694b1faf40d1be175dc1830e75e/turing-machines/p-equals-np-285/INTERFACE.md) ·
  [Verification](https://github.com/Mira-Cult/math/blob/8f62b15deefa2694b1faf40d1be175dc1830e75e/turing-machines/p-equals-np-285/VERIFICATION.md)
- The 266/267 pair has a conventional proof with its own published
  source and checks. Its smaller dimensions carry no proof transfer
  from the 284/285 pair. [Proof](https://github.com/Mira-Cult/math/blob/8f62b15deefa2694b1faf40d1be175dc1830e75e/turing-machines/np-equals-conp/beeper266/PROOF.md) ·
  [Verification](https://github.com/Mira-Cult/math/blob/8f62b15deefa2694b1faf40d1be175dc1830e75e/turing-machines/np-equals-conp/beeper266/VERIFICATION.md)

Both formalized packets pin Lean v4.33.1, Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`, and formal-conjectures
`5a2fb85045c86e4a184b15ce7531ba199a3c4580`. The separate upstream
projects provide the cited complexity theorems. Local reproduction covers
exact table imports and the trace shift. The upstream proof closures were
inspected at the cited endpoints and remain external dependencies of the
complexity reductions. A Silmaril proof port would also need a
semantic bridge to the upstream literal machine and either compatible
reuse terms for upstream proof code or an independent proof.

## Reproduce the exact imports

With network access, Python 3.11+ and the Silmaril Lake environment:

```sh
python3 -I tools/busy-beaver/verify_external.py
```

The script checks the six raw file hashes, the embedded marked and companion
copies for both formalized packets, and the published quotient maps for the
two NP/coNP packets. Lean validates the headers, dimensions, ordered rows,
writes, moves, destinations and selected event. Rendering the imported
`Beeper` through `TableCode` recovers the original bytes. The quotient
checker reads every companion cell. The default invocation discards the
downloaded files after validation. The ordinary test build exercises the
decoder, quotient check and observation indices on small local fixtures
without fetching the release packets.

Keep just the checked 284/285 pair in a local scratch directory outside
the checkout to consume it from Lean:

```sh
local_tables=$(mktemp -d)
python3 -I tools/busy-beaver/verify_external.py --packet beeper284 --output-dir "$local_tables"
```

The files are placed under `$local_tables/np-equals-conp/beeper284`
after the digest, round-trip and quotient checks. To load the marked
table in a Lean program, pass that local `events.tm` path to a function
such as the following. The loader reads only the supplied file.

```lean
module

public import Silmaril.Computability.BusyBeaver.Cryptids.External.Defs

open Silmaril.Computability.BusyBeaver.Cryptids.External

public def load284 (path : System.FilePath) : IO (Beeper 283) := do
  let text ← IO.FS.readFile path
  let some table := Beeper.parse (maxState := 283) (.transition 99 1) text
    | throw (IO.userError "invalid 284-state marked table")
  return table
```

The corresponding companion parser is
`Beeper.parse (maxState := 284) (.exit 1)`. These parsers check format and
event placement. The explicit verifier checks the release digests.
`Beeper.program` and `Beeper.tableCode` give the existing arbitrary-size ordinary table
interfaces for composition, with the observer available separately as
`Beeper.beepAt`. This adapter uses the existing indexed decoder.
`Beeper.tableCode_decode` checks that decoding the canonical code gives
the exact imported ordinary program. This is the code used by the
composition theorem in #6339.
[Composition #6339](https://github.com/hiloopai/silmaril-lean/pull/6339) ·
[Lean decoder](../../../Silmaril/Computability/BusyBeaver/Cryptids/External/Defs.lean) ·
[Lean trace theorem](../../../Silmaril/Computability/BusyBeaver/Cryptids/External/Thms.lean) ·
[Reproduction script and pins](../../../tools/busy-beaver/verify_external.py)
