# bbchallenge Cryptids catalogue

This catalogue follows Cryptids revision **11900**, dated 2026-11-30 04:06 UTC,
and Main Page revision **11823**. The MediaWiki revision SHA-1 fields are
`64b7783c2bc26833ab953c41edae52b8326fc673` and
`d753f45329efe721e7f4458ed27d180c2d5b5560`, respectively. The wiki tables
are transcribed under CC BY 4.0 with attribution to their listed discoverers
and the bbchallenge wiki contributors. The linked Hydra attachment is by
Iijil and was uploaded by Cosmo. The original terms and program strings are
preserved. Lambda terms also have a separate binary encoding.
[Cryptids](https://wiki.bbchallenge.org/w/index.php?oldid=11900) ·
[Contributors](https://wiki.bbchallenge.org/w/index.php?title=Cryptids&action=history) ·
[Main Page](https://wiki.bbchallenge.org/w/index.php?oldid=11823) ·
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

MediaWiki served both fixed revisions as wikitext through its API.
[Cryptids revision API](https://wiki.bbchallenge.org/w/api.php?action=parse&oldid=11900&prop=wikitext&format=json) ·
[Main Page revision API](https://wiki.bbchallenge.org/w/api.php?action=parse&oldid=11823&prop=wikitext&format=json)

## Reading and running the literals

The declarations are under `Silmaril.Computability.BusyBeaver.Cryptids`.
[Defs](../../../Silmaril/Computability/BusyBeaver/Cryptids/Defs.lean) has the
wiki's short codes. [Published.Defs](../../../Silmaril/Computability/BusyBeaver/Cryptids/Published/Defs.lean)
reads larger literals from [data/busy-beaver/cryptids](../../../data/busy-beaver/cryptids).
[Other.Defs](../../../Silmaril/Computability/BusyBeaver/Cryptids/Other/Defs.lean) and
[BinaryLambda.Cryptids.Defs](../../../Silmaril/Calculi/BusyBeaver/BinaryLambda/Cryptids/Defs.lean)
hold the other-model literals. The coverage tables are in wiki order.
“Wiki” identifies an inline literal in the pinned revision. “Published” points
to a bundled table with upstream and normalized hashes below. “External”
means the file is available at the pinned source. Individual reasons are given
where a table is absent from Lean.

- Ordinary short notation has rows A onward and columns 0 onward. A cell
  `1RB` writes 1, moves right one place, and enters B. The head starts at
  cell 0 on an all-zero, bi-infinite tape in A. `Literal.table` preserves
  the original `---` versus an explicit out-of-range target such as
  `0RZ`. In `Literal.program` both cause a final attempted step, leaving
  the configuration unchanged. The wiki also describes a physical halt
  action with a final write and move, and the TNF interpretation of
  undefined cells as unfilled choices. The catalogue leaves each published
  `---` unchanged. [Turing machine](https://wiki.bbchallenge.org/w/index.php?oldid=8545#Standard_text_format) ·
  [Standard format](https://www.sligocki.com/2022/10/09/standard-tm-format.html) ·
  [TM template](https://wiki.bbchallenge.org/w/index.php?oldid=9602) ·
  [WrapTM template](https://wiki.bbchallenge.org/w/index.php?oldid=9599)
- The normalized indexed data uses one LF-terminated row per working state
  and one column per read symbol, both in source order. A cell is `---` or
  `write:move:target` in decimal, with the original L/R moves. The checked
  decoder requires the declared dimensions, valid writes, and a working or
  explicitly declared terminal target. These binary tables start in row
  0 on blank 0 at head 0. Chang's tables perform the listed writes and moves
  into terminal indices 192, 196 and 334 respectively. `toPhysicalMachine`
  keeps those actions and stops on entry into `none`; `toMachine`
  supplies the BB attempted-halt observation. Riesel45 uses original row
  order including `S` at index 0, with names listed separately. Its
  `H` is a working state. Riemann744 uses the existing named-table decoder
  with original names and row order. Its normalized format annotates
  `!ENTRY` and lowercases move letters. The source's `1 R HALT` is preserved.
- Wiki BBB observes *entry* into the named beep state. An explicitly marked
  transition signals on that transition's attempt, only if it executes.
  Time zero is silent. The public Collatz17 construction specifies *exit*
  from O on either symbol. Gregory Morse's tables observe visits to their
  indicated states after execution, and its native formats document
  `---` as unreachable entries. The catalogue retains those cells as
  undefined in the typed execution model. The bounded tape contents read at
  beeps in particular upstream implementations are source-specific
  observations. The native P = NP simulator prints step, leftmost nonzero
  position and the tape word at each beep. The twin-prime simulator prints
  step and population of ones. The catalogue exposes Boolean events and
  the original machine tape.
  [P = NP simulator](https://github.com/GregoryMorse/NP-complete/blob/b87faf70be7cc4154d3cafc1a3ba63334d4ea7f5/native/psim.c) ·
  [Twin-prime simulator](https://github.com/GregoryMorse/NP-complete/blob/b87faf70be7cc4154d3cafc1a3ba63334d4ea7f5/twin/twsim.c)
  [Wiki BBB](https://wiki.bbchallenge.org/w/index.php?oldid=11719) ·
  [Collatz17 source](https://github.com/Mira-Cult/math/blob/6fddf84c6226bd97000bea7c78d4a815349c88b9/turing-machines/collatz/beeping17/README.md#statement-and-machine-model) ·
  [Native format and observations](https://github.com/GregoryMorse/NP-complete/blob/b87faf70be7cc4154d3cafc1a3ba63334d4ea7f5/README.md#machine-format)

## Coverage

### Cryptids at the Edge

The row numbers are one-based within the Edge table. The six bullets after
the table are recorded as chaotic machines, as the wiki labels them.

| Row | Entry | Lean literal | Dimensions |
| --- | --- | --- | --- |
| 1 | Bigfoot, original and binary compilation | `bigfoot33`, `bigfoot7` | 3 × 3, 7 × 2 |
| 2 | Hydra | `hydra` | 2 × 5 |
| 3 | Bonus cryptid | `bonusCryptid` | 2 × 5 |
| 4 | Antihydra | `antihydra` | 6 × 2 |
| 5 | Lucy's Moonlight | `lucysMoonlight` | 6 × 2 |
| 6 | Unnamed | `edge06` | 6 × 2 |
| 7 | Unnamed | `edge07` | 6 × 2 |
| 8 | Unnamed | `edge08` | 6 × 2 |
| 9 | Unnamed | `edge09` | 6 × 2 |
| 10 | Space Needle | `spaceNeedle` | 6 × 2 |
| 11 | Unnamed | `edge11` | 6 × 2 |
| 12 | Unnamed | `edge12` | 6 × 2 |
| 13 | Unnamed | `edge13` | 6 × 2 |
| 14 | Unnamed | `edge14` | 6 × 2 |
| 15 | Unnamed | `edge15` | 6 × 2 |
| 16 | Unnamed | `edge16` | 6 × 2 |
| 17 | Unnamed | `edge17` | 6 × 2 |
| 18 | Unnamed | `edge18` | 6 × 2 |
| 19 | Unnamed | `edge19` | 6 × 2 |
| 20 | Unnamed | `edge20` | 6 × 2 |
| 21 | Unnamed | `edge21` | 6 × 2 |
| Bullet 1 | Chaotic | `chaotic01` | 6 × 2 |
| Bullet 2 | Chaotic | `chaotic02` | 6 × 2 |
| Bullet 3 | Chaotic | `chaotic03` | 2 × 5 |
| Bullet 4 | Chaotic | `chaotic04` | 2 × 5 |
| Bullet 5 | Chaotic | `chaotic05` | 2 × 5 |
| Bullet 6 | Chaotic | `chaotic06` | 2 × 5 |

### Larger Cryptids

| Wiki entry | Domain or variant | Coverage |
| --- | --- | --- |
| ZF/ZFC consistency | 192 × 2 | Published `zf192`; all 384 actions match the upstream Lean statement, including the physical exit on row 0, read 1. |
| ZF/ZFC consistency | 152 × 9, 143 × 11, 117 × 12 | External source tables; repository has no indicated redistribution license. The 376-instruction bound is for 117 × 12 only. The source now supplies a scoped Metamath Zero proof for that variant. [Pinned sources](https://github.com/calr3/tinycryptids/tree/3450861bde630a0be941a7f2789e78f0d58f6c82/zfc_nsymbols) |
| NF+CS consistency | 197 × 2 | External table; no reuse terms found. Start label `k:64`. [NF+CS](https://github.com/wlad-svennik/notes/tree/caf3f80fb0b40beeade8ba7a61095d372c2c4462/nf-cs-bb197) |
| NF+AxCount consistency | 182 × 2 | External table; no reuse terms found. Start label `k:74`. [NF+AxCount](https://github.com/wlad-svennik/notes/tree/caf3f80fb0b40beeade8ba7a61095d372c2c4462/nf-axcount-bb182) |
| NF consistency | 173 × 2 | External table; no reuse terms found. Start label `k:74`. [NF](https://github.com/wlad-svennik/notes/tree/caf3f80fb0b40beeade8ba7a61095d372c2c4462/nf-bb173) |
| Peano arithmetic consistency | 196 × 2 | Published `pa196`. |
| ZFC+I3 consistency | 334 × 2 | Published `zfcI3334`. |
| Strong Erdős ternary | 15 × 2 and 5 × 4 | Wiki `strongErdos15`, `strongErdos54`. The linked 2021 long forms use their own state names. [15 × 2](https://docs.bbchallenge.org/other/powers_of_two_15_2.txt) · [5 × 4](https://docs.bbchallenge.org/other/powers_of_two_5_4.txt) |
| Strong Erdős ternary | 14 × 2 | Wiki `strongErdos14`. Numeric artifact matches by state index. [Artifact](https://github.com/google-deepmind/cryptids/tree/745c4e27153c4f748f3304625e65228bec127145/artifacts/erdos_ternary_14) |
| Sloane ternary | 6 × 4 | Wiki `sloane64`; explicit `2RZ`. |
| Ternary variant 1 | 4 × 4 | Wiki `ternaryVariant144`; explicit `1RZ`. |
| Ternary variant 2 | 15 × 2 | Wiki `ternaryVariant215`. |
| Weak Collatz | 124 × 2, 43 × 4 | External 2021 tables. The first gives blank 0; the second names start `plus_one_not_done_reset_mark`. Redistribution terms for these standalone files were not found. [124 × 2](https://docs.bbchallenge.org/other/weak_Collatz_conjecture_124_2.txt) · [43 × 4](https://docs.bbchallenge.org/other/weak_Collatz_conjecture_43_4.txt) |
| Weak Collatz | 14 × 2, 10 × 3 | Wiki `weakCollatz14`, `weakCollatz103`. Both end via explicit `0RZ` or `1RZ`, respectively. [Source](https://github.com/calr3/tinycryptids/tree/3450861bde630a0be941a7f2789e78f0d58f6c82/weakcollatz) |
| 5n+1 | 9 × 2 | Wiki `fiveNPlusOne9`. [Author's forum post](https://forum.collatzworld.com/t/the-simplest-unsolved-math-problem/221/9) |
| 5n+1 | 8 × 3 | Wiki `fiveNPlusOne83`. |
| Conway Amusical | 8 × 2 | Wiki `conwayAmusical8`. [Author's forum post](https://forum.collatzworld.com/t/the-simplest-unsolved-math-problem/221/7) |
| Goldbach | 25 × 2 | Wiki `goldbach25`. The original gist also contains 27- and 31-state data outside this row. [Gist revision](https://gist.github.com/anonymous/a64213f391339236c2fe31f8749a0df6/5dd953cf549ec98e7f9ac046f7af01ac3523e292) · [Lean proof source](https://github.com/lengyijun/goldbach_tm/tree/6cd292062516a0a14ea1b34f2ab75154cae7ab1e/GoldbachTm/Tm25) |
| Goldbach | 21 × 2 | Wiki `goldbach21`. [Numeric artifact](https://github.com/google-deepmind/cryptids/blob/745c4e27153c4f748f3304625e65228bec127145/artifacts/goldbach_21/machine.txt) |
| Goldbach | 19 × 2 | Wiki `goldbach19`. |
| Goldbach | 10 × 6 | Wiki `goldbach106`. [Source](https://github.com/calr3/tinycryptids/tree/3450861bde630a0be941a7f2789e78f0d58f6c82/goldbach) |
| Fermat prime | 25 × 2 | Wiki `fermatPrime25`; `0LZ` remains explicit. [Source](https://github.com/calr3/tinycryptids/tree/3450861bde630a0be941a7f2789e78f0d58f6c82/fermatprimes) |
| Odd multiply perfect | 23 × 3 | Wiki `oddMultiplyPerfect233`. |
| Odd perfect | 24 × 2 | Wiki `oddPerfect24`. [Published checker](https://www.lirmm.fr/~ochem/opn/opn24.py) · [Lean source](https://github.com/veljjanoski/odd-perfect-machine/tree/927edc2b77764e8db26807646e9e549d9de54e95) |
| Odd perfect | 37 × 2 | External named table; no redistribution license found. [Table](https://github.com/calr3/tinycryptids/blob/3450861bde630a0be941a7f2789e78f0d58f6c82/oddperfect/machines/oddperfect_37.txt) |
| Brocard | 28 × 2 | Published `brocard28`. The wiki's link was absent at the inspected DeepMind main revision; the merged PR's pinned commit and head have identical bytes. [Source PR](https://github.com/google-deepmind/cryptids/pull/27) |
| Brocard | 27 × 2 | Published `brocard27`, independently pinned at its author branch. Deleting the 28-state startup is an upstream explanation. |
| Kurepa | 38 × 2 | External named table; no redistribution license found. [Table](https://github.com/calr3/tinycryptids/blob/3450861bde630a0be941a7f2789e78f0d58f6c82/kurepa/machines/kurepa_38.txt) |
| Kurepa | 19 × 2 | Wiki `kurepa19`. Author branch artifact. [PR #36](https://github.com/google-deepmind/cryptids/pull/36) · [Table](https://github.com/veljjanoski/cryptids/blob/44e4391e3c8d698f69972585ba94c48db734f4e8/artifacts/kurepa_19/machine.txt) |
| Legendre | 21 × 2 | Wiki `legendre21`. Author branch artifact. [PR #32](https://github.com/google-deepmind/cryptids/pull/32) · [Table](https://github.com/veljjanoski/cryptids/blob/fed742b7b2caf331bb7b7429c406e0f74742b821/artifacts/legendre_21/machine.txt) |
| Oppermann | 22 × 2 | Wiki `oppermann22`. Author branch artifact. [PR #34](https://github.com/google-deepmind/cryptids/pull/34) · [Table](https://github.com/veljjanoski/cryptids/blob/621cc85ab232b6e7819def47061fd57aab48a89e/artifacts/oppermann_22/machine.txt) |
| Sierpiński | 60 × 2 | External named table; no redistribution license found. [Table](https://github.com/calr3/tinycryptids/blob/3450861bde630a0be941a7f2789e78f0d58f6c82/sierpinski/machines/sierpinski_60.txt) |
| Riesel | 68 × 2 | External named table; no redistribution license found. [Table](https://github.com/loader3229/tinycryptids/blob/ec7fe147f0f7619c339b66aa96fe5bc226b2d5f9/riesel/machines/riesel_min.txt) |
| Riesel | 45 × 2 | Published `riesel45`, plus source state labels. |
| Laver table | 27 × 2 | External labeled table. Start `Q9`, blank 0, terminal `HALT` external. No redistribution license found. [Table](https://github.com/hzyhhzy/laver-table-atlas/blob/6f3f86779f7d17b6530598e7ea1a52e9c62f6a55/busy-beaver/q5-27/machine.tm) |
| Hydra compiled | 9 × 2 | Wiki `hydra9`; `hydra9Variants` preserves all 24 attached tables. The second attached row differs from the inline table only by the explicit terminal action `1RZ`. [Attachment description](https://wiki.bbchallenge.org/w/index.php?oldid=221) · [Attachment](https://wiki.bbchallenge.org/w/images/4/4b/Hydra_9_states.txt) |
| Fermat's Last Theorem | Randels, under 400 states claimed | No literal table in the cited dissertation. Construction described by flowchart, pp. 81–82. [Dissertation](https://etd.ohiolink.edu/acprod/odb_etd/etd/r/1501/10?clear=10&p10_accession_num=osu1486567232687544) |
| Fermat's Last Theorem | 90 × 2 | External named table; no redistribution license found. [Table](https://github.com/calr3/tinycryptids/blob/3450861bde630a0be941a7f2789e78f0d58f6c82/fermat/machines/fermat_90.txt) |
| Riemann hypothesis | 744 × 2 | Published `riemann744`. |
| Riemann hypothesis | 120 × 2 | Appendix I supplies the exact quintuples and a downloadable listing. Start 0, blank 0, explicit `H`. Paper declares CC BY-NC-ND 4.0; the converted table is omitted. [Appendix I](https://arxiv.org/html/2609.30306v1#A9) |
| Riemann hypothesis | 95 × 2 | Published `riemann95`. |

The cited earlier Brocard, Legendre, Oppermann and Riesel machines, and the
older consistency machines in the Logical independence history, are external
comparators. In particular, K230 and Wade549 are separate constructions
from the ZF192 row. The 43-state Brocard paper and separate RH 104-state
artifact are also outside the listed machine cells. The wiki's Riemann
status wording is editorial. The catalogue carries the tables and source
references independently of claims about RH or GRH.
[Logical independence](https://wiki.bbchallenge.org/w/index.php?oldid=11926) ·
[Brocard paper](https://arxiv.org/abs/2605.20215) ·
[RH 104](https://github.com/google-deepmind/cryptids/tree/745c4e27153c4f748f3304625e65228bec127145/artifacts/riemann_104)

### Beeping Busy Beaver

| Wiki entry | Domain | Coverage and observation |
| --- | --- | --- |
| Mother of Giants | 5 × 2 | Wiki `mother1RC`, plus `mother1LC`, `mother1LA` and `mother0LC` from the linked family page for “3 others”. `motherTemplate` is the parent, and `mother0RC`, `mother0LD`, `mother1RD`, `mother0RD` are further family alternates. The Cryptids row gives no beep selector. The BBB champion page specifies C for `mother0RC`; the family page discusses last state visits. [Family](https://wiki.bbchallenge.org/w/index.php?oldid=9920) · [BBB champions](https://wiki.bbchallenge.org/w/index.php?oldid=11719#Champions) |
| Weak Erdős ternary | 4 × 4 and 5 × 4 | Wiki `weakErdos44` marks C reading 0; `weakErdos54` marks state D. |
| Fermat primes | 16 × 2 | Wiki `fermatPrimes16` marks P. [Source](https://github.com/calr3/tinycryptids/tree/3450861bde630a0be941a7f2789e78f0d58f6c82/fermatprimesinf) |
| Twin primes (Reams) | 18 × 2 | Wiki `twinPrimes18` marks N reading 0. [Source](https://github.com/calr3/tinycryptids/tree/3450861bde630a0be941a7f2789e78f0d58f6c82/twinprimes) |
| Collatz | 17 × 2 | Wiki `collatz17`; `collatzBeeper` uses the author's exits from O. All 34 actions match the author file. [Table](https://github.com/Mira-Cult/math/blob/6fddf84c6226bd97000bea7c78d4a815349c88b9/turing-machines/collatz/beeping17/collatz_beeping17.tm) |
| P = NP (Mira-Cult) | 285 / 286 × 2 | External marked table (121 reading 1) and state-1 exit companion; no redistribution license granted. [Package](https://github.com/Mira-Cult/math/tree/8f62b15deefa2694b1faf40d1be175dc1830e75e/turing-machines/p-equals-np-285) |
| NP = coNP (Mira-Cult) | 284 / 285 × 2 | External marked table (99 reading 1) and state-1 exit companion; no repository license. [Package](https://github.com/Mira-Cult/math/tree/8f62b15deefa2694b1faf40d1be175dc1830e75e/turing-machines/np-equals-conp/beeper284) |
| NP = coNP (Mira-Cult) | 266 / 267 × 2 | External marked table (104 reading 1) and state-1 exit companion; no repository license. [Package](https://github.com/Mira-Cult/math/tree/8f62b15deefa2694b1faf40d1be175dc1830e75e/turing-machines/np-equals-conp/beeper266) |
| P = NP (Morse) | 278 × 2 | Published `pEqualsNp278`, state 10. |
| P = PSPACE | 291 × 2 | Published `pEqualsPspace291`, state 10. |
| P = PP | 295 × 2 | Published `pEqualsPp295`, state 15. |
| NP = coNP (Morse) | 317 × 2 | Published `npEqualsConp317`, state 7. |
| Integer factorization in P | 324 × 2 | Published `factorization324`, state 5. |
| Discrete logarithms modulo primes in P | 400 × 2 | Published `discreteLog400`, state 4. |
| Linear-time multiplication | 403 × 2 | Published `linearMultiply403`, state 30. The upstream README distinguishes the fixed table from an earlier table of the same size in the registry. [Upstream note](https://github.com/GregoryMorse/NP-complete/blob/b87faf70be7cc4154d3cafc1a3ba63334d4ea7f5/README.md#validation-summary) |
| Graph isomorphism in P | 415 × 2 | Published `graphIsomorphism415`, state 4. The wiki's linked `MainGI.lean` path was absent at this revision. |
| Linear-size NTT circuits | 469 × 2 | Published `linearNtt469`, state 12. |
| Twin primes (Morse) | 19 × 2 | Published `twinPrimes19`, state 5 (F / BP). The design notes describe an 18-state transition variant without a separate literal; it is distinct from the 18-state Reams row. [Design](https://github.com/GregoryMorse/NP-complete/blob/b87faf70be7cc4154d3cafc1a3ba63334d4ea7f5/twin/README.md) |
| NP ⊆ P/poly | 325 × 2 | Published `npInPPoly325`, state 6. |
| promise-P = promise-BPP | 333 × 2 | Published `promiseBpp333`, state 15. |
| L = P | 373 × 2 | Published `lEqualsP373`, state 6. |
| L = NL | 415 × 2 | Published `lEqualsNl415`, state 6. |
| Linear-time GF(2) matrix multiplication | 494 × 2 | Published `linearMatrixMultiply494`, state 30. |

The six mark/companion files above were retrieved. In each pair, both tapes
start all-zero at head 0 in state 0, each table is total, and the companion
specifies exits from state 1. The event-table index in Lean counts from the
configuration after zero completed transitions, while the catalogue's attempt
numbers start at 1. The respective source packages give proofs or written
arguments with different scopes. No theorem from those packages is imported.
[License scope](https://github.com/Mira-Cult/math/blob/6fddf84c6226bd97000bea7c78d4a815349c88b9/turing-machines/ATTRIBUTION.md#license-choice)

The [external beeper catalogue](external-beeper-catalogue.md) pins and verifies
the two NP/coNP pairs and the P/NP pair independently of their wiki listing.

### Other models

| Model | Wiki entry | Coverage and convention |
| --- | --- | --- |
| BitChanger | Size 23 | Wiki `bitChanger23`; 25 literal characters including the trailing `*`. No separate BitChanger model page was accessible. |
| Boolfuck | Size 24 | Wiki `boolfuck24`; all bits start false, with movement, flip and matched loops. The BB subset has no input/output instructions. [Conventions](https://wiki.bbchallenge.org/w/index.php?oldid=11460) |
| CounterScript | Size 23 | Wiki `counterScript23`; counters start at 0, with the exact published loop and move shorthand. [Conventions](https://wiki.bbchallenge.org/w/index.php?oldid=8218) |
| FRACTRAN | Fenrir | Wiki `fenrir`, plus `fenrir2` and `fenrir3` from the linked page. |
| FRACTRAN | Frankenstein's Monster | Wiki `frankenstein`. |
| FRACTRAN | Antihydra-like | Wiki `fractranAntihydra`. |
| FRACTRAN | Eleven size-23 Hydra-like cryptids | `fractranHydraLike` follows the linked table, keeping the separately listed size-22 Fenrir only in the Fenrir entry. |
| FRACTRAN | Hydra compiled | Wiki `fractranHydra`. |
| FRACTRAN | BMO1 compiled | Wiki `fractranBmo1`. |
| FRACTRAN | Size 48 | Wiki `fractran48`. |
| Lambda calculus | BBλ(74) | Wiki `term74Source`, `term74` and 74-bit round trip. |
| Lambda calculus | BBλ(179) | Wiki `term179Source`, `term179`. Its displayed term encodes to 186 bits with the linked wiki's binary rules. The label and term are both retained. |
| Lambda calculus | Strong Erdős, BBλ(289) | Linked Discord message body unavailable in the sandbox. The domain page supplies no matching literal. [Message](https://discord.com/channels/960643023006490684/1355653587824283678/1359381276766769244) |
| Pebble automaton | peBBle(12) | Wiki `pebble12`; rows encode left/right counts for 1–12 pebbles, `a` is 10, and the stay count is the remainder. Start with all 12 at the origin. Stop on stabilization. [Conventions](https://wiki.bbchallenge.org/w/index.php?oldid=11718) |
| Pebble automaton | peBBle(86) | Linked Discord message body unavailable in the sandbox. [Message](https://discord.com/channels/960643023006490684/1535695107448381591/1554751839721750569) |
| Post tag | BB_PT(11) | Wiki `postTag11`; deletion number 2, initial word `00`, rules `11111`, `20`, `1`, halt when the word has length below 2. [Conventions](https://wiki.bbchallenge.org/w/index.php?oldid=8554) |
| Register machine | Patroclus | Wiki `patroclus`. |
| Register machine | Achilles | Wiki `achilles`. |
| Register machine | Hydra compiled | Wiki `registerHydra`. |
| Register machine | 5n+1 | Wiki `registerFiveNPlusOne`. |
| Register machine | Strong Erdős ternary | Wiki `registerStrongErdos`. |
| Register machine | RH, MBB(130) | Publisher URL returned HTTP 403 and the model page supplies only the instruction and register counts. [Paper](https://www.sciencedirect.com/science/article/pii/S0304397519304633) |
| Wang tiles | ZFC, 11,487 tiles | External non-machine tiling instance. The exact set is encoded in the pinned Lean source. The input construction archive is expressly outside the proof repository's Apache license. The upstream Lean statement relates tiling to K230 nonhalting and cites a separate ZFC result. [Exact data](https://github.com/jconorgrogan/k230-wang-tiles-lean/blob/21eb67a24b391a5b20cd5f331e16ba710e1ae5da/FullPlaneData.lean) · [License scope](https://github.com/jconorgrogan/k230-wang-tiles-lean/blob/21eb67a24b391a5b20cd5f331e16ba710e1ae5da/README.md#authorship-sources-and-licence) |

FRACTRAN starts at 2; each step selects the first applicable reduced
fraction. Lambda uses one-based de Bruijn indices in the wiki text and
the existing zero-based Lean term AST. Register machines start at A
with all registers zero, and `*` is the undefined instruction.
[Fractran](https://wiki.bbchallenge.org/w/index.php?oldid=11868) ·
[Lambda calculus](https://wiki.bbchallenge.org/w/index.php?oldid=10042) ·
[Register machine](https://wiki.bbchallenge.org/w/index.php?oldid=11338)

The illustration, bibliography and Palomar index are context items.
Incomplete or unverified status in a source is kept separate from data
availability. The original 2021 Weak Collatz files explicitly give no
correctness proof. The Hydra attachment records its unverified status on
upload. The cited Brocard, Kurepa, Legendre and Oppermann PRs had merged
when checked. Discord returned the web app shell without the message
bodies. Inline wiki tables associated with Discord announcements remain
available through revision 11900.
[Palomar index](https://wiki.bbchallenge.org/w/index.php?oldid=11641)

### Exact source data

The first hash is SHA-256 of the published file bytes. The second is
SHA-256 of the normalized bundled bytes. Each indexed table is checked
in Lean by decoding and rendering it back to the bundled bytes. The
Riemann744 named table uses the existing named-table round trip and retains
the original source names, with the entry annotation documented above.

| Bundled declaration | Published file | Source SHA-256 | Bundled SHA-256 |
| --- | --- | --- | --- |
| `zf192` | [Source](https://github.com/jamesyc/BusyBeaver/blob/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/ZF192/data/zf192.tm) | `be1db915a6f40e37a601d3cb54bc0cf0d9597bdf0c75e97098cf4c201c6d5585` | `ca3ec07a9c70a69215d4baf92cbc939b9e264743614605e432dbf4cc3ffc4740` |
| `pa196` | [Source](https://github.com/jamesyc/BusyBeaver/blob/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/PA196/data/pa196.tm) | `e8bbccd4cfa325251ca95066db116b5aa766e404b0971c33c02772be1c3617a8` | `ff3e52e31896b919a08abcf20b567bc496c29bcf6a70fd97267723e4f779c3f0` |
| `zfcI3334` | [Source](https://github.com/jamesyc/BusyBeaver/blob/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/I3-334/data/zfc-i3-native-334.tm) | `50b86af5fde24402b7e2326171deff3b781c66b799f0a9854090f23edf68399d` | `7e18c63f22a56a6be9551eb83623ad92c762ca7195316e0a1f2864a1e18c30de` |
| `riemann95` | [Source](https://github.com/google-deepmind/cryptids/blob/745c4e27153c4f748f3304625e65228bec127145/artifacts/riemann_95/machine.txt) | `7e9731ed1b7c63d4e67c0f8d646f8498d9645f26e237a8604d4b7f91a6ab398d` | `a0bb06ab5c5bca54c4bbc12726814caf7e9cb6bd8fe125df13c49969489527fa` |
| `brocard28` | [Source](https://github.com/veljjanoski/cryptids/blob/481f4e3e39907304dbcad33e508bf21d80c6d5a6/artifacts/brocard_28/machine.txt) | `957e52ef4b8f40da12c9d840ea4a28369f76cbf10c384fb65012f121edc03d39` | `e5c8c361b3dedc979a018e6623da47d57f8f993bd5e0a62e02714826ca3cafc4` |
| `brocard27` | [Source](https://github.com/veljjanoski/cryptids/blob/d41dc85fdc5e20e9b91cee2d893c50a4ee836a3f/artifacts/brocard_27/machine.txt) | `97fe0a3e279374757975bada0c3e8d057cf4e47ecba28d0afa3013b3e7c439a6` | `be99b34c7e57d04b9fdf70290c93b99942fcf708307f1f4fb8389f459f5c58f4` |
| `riesel45` | [Source](https://github.com/veljjanoski/riesel-machine/blob/0f592248b7a70a04f3f9be989992ac122375e6c8/riesel_marks45.txt) | `c8ee01f0ec7130786230e75f7a9ff58bdc2da6ffde7c6094aff5fef0f5409a35` | `b705a16d534c2a627e32819cc7f82744dd6bb8e868315a70fe3881a7b626f940` |
| `pEqualsNp278` | [Source](https://github.com/GregoryMorse/NP-complete/blob/b87faf70be7cc4154d3cafc1a3ba63334d4ea7f5/machines/zp_native.txt) | `4baca4b1e426f49b1b71a729210dd9fefc5906b856b245f2750d79677d7bf195` | `1d5da2a3a202ebbb9d5c0e5f3890c4c6063142d35d3ab6662d6e10710fbc4a88` |
| `pEqualsPspace291` | [Source](https://github.com/GregoryMorse/NP-complete/blob/b87faf70be7cc4154d3cafc1a3ba63334d4ea7f5/machines/zps_native.txt) | `6ef2e22b80d54239424b70a702d8246ab077e944641eddbed0b079812d4bfc3e` | `fd297f6c00878687aaafae9fd874ae8807904c27e817de379da5706932e80193` |
| `pEqualsPp295` | [Source](https://github.com/GregoryMorse/NP-complete/blob/b87faf70be7cc4154d3cafc1a3ba63334d4ea7f5/machines/zpp_native.txt) | `9dd796bb780cc4c7dd5627c199ff4514832f4f4c67383fcdf1f5147f0826a7dc` | `2b15fe61890858f3fea6ad19e7a42957260e693a12afa9e69da240b9ab1422ef` |
| `npEqualsConp317` | [Source](https://github.com/GregoryMorse/NP-complete/blob/b87faf70be7cc4154d3cafc1a3ba63334d4ea7f5/machines/zconp_native.txt) | `7834b1867ba36d1f2610f2ba0be4863396b1b493138bfb90968eb994adb73b41` | `100ebe2d1e79292d75813710c9c45aa2e3c7254272ff85f03dc654de1fcfb3e6` |
| `factorization324` | [Source](https://github.com/GregoryMorse/NP-complete/blob/b87faf70be7cc4154d3cafc1a3ba63334d4ea7f5/machines/zfactor_native.txt) | `a5b8cf412d2ef5c73cb3306c568cc283c1142d84bb9d8b0cf62b67d989e4f1d8` | `5ce915e037a1ca294bb4efb013d8d0f1a5d815736276f8cf358ab3d16d1a2095` |
| `discreteLog400` | [Source](https://github.com/GregoryMorse/NP-complete/blob/b87faf70be7cc4154d3cafc1a3ba63334d4ea7f5/machines/zdlog_native.txt) | `a2ee419a25bcfce6ff8a1964d73bfa3cb0487970d094c691892f782851f6a113` | `b0eed7268ce3909919a85a071f85b66eec107a23f6f97330278bb08d68f1afb8` |
| `linearMultiply403` | [Source](https://github.com/GregoryMorse/NP-complete/blob/b87faf70be7cc4154d3cafc1a3ba63334d4ea7f5/machines/zmul_native.txt) | `a288d28b4259dbb88f472934832a39551b9cf8702dd281189d47b0f872ffc525` | `c1a1ecaec1ec0b7d36c7adef9a494b901412f65044a4af7c784f12c0d0a10aab` |
| `graphIsomorphism415` | [Source](https://github.com/GregoryMorse/NP-complete/blob/b87faf70be7cc4154d3cafc1a3ba63334d4ea7f5/machines/zgi_native.txt) | `acb3f65848ac646a52a090bfcb00089f466ab91b7ecc1e40ccbdef61fbe47c44` | `a5e39dea1277366bba0dbf624446cda63d3fbe150147d77cc329b61781c447bb` |
| `linearNtt469` | [Source](https://github.com/GregoryMorse/NP-complete/blob/b87faf70be7cc4154d3cafc1a3ba63334d4ea7f5/machines/zntt_native.txt) | `b2a95aa93120e706e13bc4df4d70a151c6dfd3bbe8e0304ee52f8f4114c7ff9a` | `ae603c488241c0842e663755782756a15678d8793307a9587a781ca90d42fdac` |
| `twinPrimes19` | [Source](https://github.com/GregoryMorse/NP-complete/blob/b87faf70be7cc4154d3cafc1a3ba63334d4ea7f5/machines/twinprime_native.txt) | `9f6a96d7e06cf706296bb3eea7f8d292cff4352383a7fa3cf0dda5feaaedf78c` | `ac121694ad66974c6e235021014a1057a72a81a90c7b256b5b0bd90c9646436b` |
| `npInPPoly325` | [Source](https://github.com/GregoryMorse/NP-complete/blob/b87faf70be7cc4154d3cafc1a3ba63334d4ea7f5/machines/zppoly_native.txt) | `db84698467a9cfafc576bdb811fc3fb084c7eaab753a724f922f1c893993b5cb` | `e12450099dd6aea9336a3e2a23b768bfebcf7cc783262030a52c5f4e7c65bc59` |
| `promiseBpp333` | [Source](https://github.com/GregoryMorse/NP-complete/blob/b87faf70be7cc4154d3cafc1a3ba63334d4ea7f5/machines/zbpp_native.txt) | `9707faa218924ae3986c1f697f33650a1f5125e75d16d5252a8d0d013b87aa05` | `20a34227626fc1a79ae2dee19caca0e5fdbf71588b27183a799430331b8a795a` |
| `lEqualsP373` | [Source](https://github.com/GregoryMorse/NP-complete/blob/b87faf70be7cc4154d3cafc1a3ba63334d4ea7f5/machines/zlp_native.txt) | `36813c86845e1034bab02cd2ab7ec2c56429645e9defd4ce27732c13031c1961` | `f93b258572badfd21579b38e64647945810c3e015d4998dfa18f830cb05dc2ce` |
| `lEqualsNl415` | [Source](https://github.com/GregoryMorse/NP-complete/blob/b87faf70be7cc4154d3cafc1a3ba63334d4ea7f5/machines/zlnl_native.txt) | `4df46b4a6b808d782c7b2292a3ab27de96bbcff04df8cd18a26e7b59f80b03e8` | `a137ba6fbccafc69d9c8381328e31dd9cba971a453a47e54612e3786462a4b3d` |
| `linearMatrixMultiply494` | [Source](https://github.com/GregoryMorse/NP-complete/blob/b87faf70be7cc4154d3cafc1a3ba63334d4ea7f5/machines/zmm_native.txt) | `1eb332b3d592d760be2ad426d093a3220deb96cad9cfe6293c002f24185ba387` | `d1b23f5970c1e6237fd845b133b5c6fa8c7de325b0989c32a25086dfa3e56957` |
| `riemann744` | [Source](https://github.com/sorear/metamath-turing-machines/blob/0b8032c35bfb2107d94023f6ca2c2ffe6067faa8/machines/2016-riemann-matiyasevich-aaronson-744/riemann.tm) | `de0084433909f2600a5052eeb0bb2acd9b0ac315078abd1b92d4f3595601dd31` | `b201a5e226bd14a3ca2cf39104c29d03414addf37c98ffef650c9bc4de2e4778` |

Additional exact source bytes inspected in the sandbox:

| Source | SHA-256 |
| --- | --- |
| [Hydra attachment](https://wiki.bbchallenge.org/w/images/4/4b/Hydra_9_states.txt) | `1835612ff406b9527db9b468ea36177e86b191cf2ea80aece3b301b3f8b477bf` |
| [2021 Strong Erdős 15](https://docs.bbchallenge.org/other/powers_of_two_15_2.txt) | `f9de29f3b3b06e55afbe61baddf317347b224a1a2203b4cf35f4027da1ecd9ac` |
| [2021 Strong Erdős 5 × 4](https://docs.bbchallenge.org/other/powers_of_two_5_4.txt) | `c68cc10e23a3fc16b1357c422e171c32c2b5b42520f0867acc4b0927e33dff52` |
| [2021 Weak Collatz 124](https://docs.bbchallenge.org/other/weak_Collatz_conjecture_124_2.txt) | `95a8409da0cff032459065fca6c284feb7571e92b5bb5fb3aa27cdeb16bdfc9b` |
| [2021 Weak Collatz 43 × 4](https://docs.bbchallenge.org/other/weak_Collatz_conjecture_43_4.txt) | `6e3590a5dae57dd99ac01ab57c909adceb4ab077391ee7589d9a9fc43fce8282` |
| [ZF192 upstream theorem rows](https://github.com/jamesyc/BusyBeaver/blob/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/ZF192/ProofSources/ZF192/Palomar/HistoryDefinition.lean) | `389604917578086f2b660b8c60ccb5aee97c78c307a280f0d0f35a84580527f9` |
| [ZF152 × 9](https://github.com/calr3/tinycryptids/blob/3450861bde630a0be941a7f2789e78f0d58f6c82/zfc_nsymbols/machines/zfc_9sym_409.txt) | `aa9c2c55add6de16ea07e435ad0bc4034b2d90a06c29ea1182927108a953d9fa` |
| [ZF143 × 11](https://github.com/calr3/tinycryptids/blob/3450861bde630a0be941a7f2789e78f0d58f6c82/zfc_nsymbols/machines/zfc_11sym_402.txt) | `77154922d5b7d904083175ffe25fad6d99f674836f3a801bea71221ad05072e8` |
| [ZF117 × 12](https://github.com/calr3/tinycryptids/blob/3450861bde630a0be941a7f2789e78f0d58f6c82/zfc_nsymbols/machines/zfc_12sym_376.txt) | `11986b741c9b86e53a30ed1b642b8c3f2f35c4314ba11e599db0b66a7295f5f9` |
| [NF197+CS](https://github.com/wlad-svennik/notes/blob/caf3f80fb0b40beeade8ba7a61095d372c2c4462/nf-cs-bb197/NF_CS_197.tm) | `948492f1d299acb09b0d3464c5de7ef6e5d510bc09398324a9610c65f52cbbf3` |
| [NF182+AxCount](https://github.com/wlad-svennik/notes/blob/caf3f80fb0b40beeade8ba7a61095d372c2c4462/nf-axcount-bb182/machine.tm) | `d99fe0163acc608b1bed679e9c72a941bd05d37c285e6db0a12cb111eca25e7b` |
| [NF173](https://github.com/wlad-svennik/notes/blob/caf3f80fb0b40beeade8ba7a61095d372c2c4462/nf-bb173/NF_173.tm) | `ca0c0924b4f4008b19fd2b63f5c07b244c4573ad338dcd5b8267cf2e7a02990a` |
| [Odd-perfect 37](https://github.com/calr3/tinycryptids/blob/3450861bde630a0be941a7f2789e78f0d58f6c82/oddperfect/machines/oddperfect_37.txt) | `eeadaf8859e73830c2904ce990037afcf328e3e21e28f06f78690ad0bac1dd4e` |
| [Kurepa38](https://github.com/calr3/tinycryptids/blob/3450861bde630a0be941a7f2789e78f0d58f6c82/kurepa/machines/kurepa_38.txt) | `3fdd5b814786ac26ebc0c5bcee9d52c862b03bc4221a9683dfde97f792fc97ea` |
| [Sierpiński60](https://github.com/calr3/tinycryptids/blob/3450861bde630a0be941a7f2789e78f0d58f6c82/sierpinski/machines/sierpinski_60.txt) | `5c2b7f4d892966e577005e792963d7db3ffa4c815c6d94c94266680e51c75d9e` |
| [Fermat90](https://github.com/calr3/tinycryptids/blob/3450861bde630a0be941a7f2789e78f0d58f6c82/fermat/machines/fermat_90.txt) | `b2283c0a484c0d893c7fbbf4b1da8435de5e0ba7ea2a6f97e10dd84a8717e7ea` |
| [Riesel68](https://github.com/loader3229/tinycryptids/blob/ec7fe147f0f7619c339b66aa96fe5bc226b2d5f9/riesel/machines/riesel_min.txt) | `a1fe5080c217189dffb434c81d69031a14c2cbe1c5145470aeaef36a1b7bf13d` |
| [Laver table q(5)](https://github.com/hzyhhzy/laver-table-atlas/blob/6f3f86779f7d17b6530598e7ea1a52e9c62f6a55/busy-beaver/q5-27/machine.tm) | `7e1af8c05492434e3aa2be36f89cb329e5584b29fd449d83c67b9b94c7778a28` |
| [Collatz17 author file](https://github.com/Mira-Cult/math/blob/6fddf84c6226bd97000bea7c78d4a815349c88b9/turing-machines/collatz/beeping17/collatz_beeping17.tm) | `88f60c6fcbd05cd3ce1dd1f821c4f07133b18b1cbf5a5e44bdad245be99215f0` |
| [P = NP marked](https://github.com/Mira-Cult/math/blob/8f62b15deefa2694b1faf40d1be175dc1830e75e/turing-machines/p-equals-np-285/events.tm) | `1aeafb43c7a9a8f599476ea23bbb5723506d33ca26e5186771fb942a88ad19d7` |
| [P = NP companion](https://github.com/Mira-Cult/math/blob/8f62b15deefa2694b1faf40d1be175dc1830e75e/turing-machines/p-equals-np-285/companion.tm) | `12fba54d7e9c51ca6e149ae4103a3753378a7cff7cfb3e66bcda19804bfeb880` |
| [NP = coNP (284) marked](https://github.com/Mira-Cult/math/blob/8f62b15deefa2694b1faf40d1be175dc1830e75e/turing-machines/np-equals-conp/beeper284/events.tm) | `0c924f63d3cdd89f97078aef409010fa868b189466ab186a17e105f81e9279aa` |
| [NP = coNP (284) companion](https://github.com/Mira-Cult/math/blob/8f62b15deefa2694b1faf40d1be175dc1830e75e/turing-machines/np-equals-conp/beeper284/companion.tm) | `5b2e39f9df0b872c0854273df7f2b7f050fdce525363538dea5c9dfabdcad868` |
| [NP = coNP (266) marked](https://github.com/Mira-Cult/math/blob/8f62b15deefa2694b1faf40d1be175dc1830e75e/turing-machines/np-equals-conp/beeper266/events.tm) | `c5b0a16ce6edba5df3372ab9d6290db8d7ca747a6660a9d10f3a9d1fc8e5331c` |
| [NP = coNP (266) companion](https://github.com/Mira-Cult/math/blob/8f62b15deefa2694b1faf40d1be175dc1830e75e/turing-machines/np-equals-conp/beeper266/machine.tm) | `668c5c91d2510aadc0fac6342f80fc3f4d248d6a2fd828d375a45b57e780e712` |
| [Riemann120 Appendix I listing](https://arxiv.org/html/2609.30306v1#A9) | `a2afe57e06747c212016ebfc5b2d9ac20a0c527f9a97bf4040581885257acb75` |

The bundled files carry the applicable notices. The Chang, O'Rear and
Veljjanoski Riesel tables use their upstream MIT terms. The Morse tables
and DeepMind artifacts (including the Brocard branch) use Apache-2.0.
Morse's per-machine metadata was checked against the source's trimmed
one-line hashes and beep indices. The original file hashes above include
end-of-file whitespace.
[Notices](../../../data/busy-beaver/cryptids)

## Checked equivalences and limits

- **ZF192.** The public table's 384 quintuples were compared cell-for-cell
  to `PalomarZF192History.literalRows`, including the write, move, and
  target 192 on row 0 reading 1. Lean's
  `zf192_step_eq_filter_physical` relates the exact table's working
  steps in the attempted-halt and physical views and the executable
  check observes the terminal move on that row. The opposite projections
  share the working prefix; the physical terminal configuration is
  present only in the physical view. `zf192HaltingPoint` uses the
  existing halting catalogue's BB witness and cost convention. Upstream
  `exact192Claim` ties the physical run to the named ZF presentation
  and has distinct consistency and Σ₁-soundness hypotheses. The
  upstream theorem is cited here and has not been transported into
  Silmaril's ZF/ZFC encoding.
  [Upstream theorem](https://github.com/jamesyc/BusyBeaver/blob/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/ZF192/ProofSources/ZF192/Solution.lean) ·
  [Statement](https://github.com/jamesyc/BusyBeaver/blob/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/ZF192/ProofSources/ZF192/Statement.lean)
- **Collatz17.** The exact wiki short string equals the author's literal
  after dropping the final newline. Lean checks `collatz_entry_exit` for
  every positive entry time and `eventuallySilent_iff_entry` for the two
  observations. `collatz17BeepingPoint` reuses the state-exit evidence
  catalogue. An independent sparse-tape replay gives the first six exits
  at attempts 6, 17, 26, 150, 161 and 172, checked again in Lean.
  `CollatzTM.Sequential.infinitely_often_iff` concerns the separately
  compiled 56-state, nine-symbol machine. Its trace and per-round beep
  count differ from Collatz17's triangular count. The 17-state
  source's three macro equivalences are a written proof.
  [Collatz17 proof](https://github.com/Mira-Cult/math/blob/6fddf84c6226bd97000bea7c78d4a815349c88b9/turing-machines/collatz/beeping17/README.md#proof-of-the-global-theorem) ·
  [Sequential Collatz](collatz-sequential-tm.md) ·
  [Sequential proof #6062](https://github.com/hiloopai/silmaril-lean/pull/6062)
- **Other published comparisons.** The Strong Erdős 14, Goldbach 21,
  Kurepa 19, Legendre 21 and Oppermann 22 wiki cells were compared to
  their numeric artifacts after replacing state letters by row indices.
  Odd-perfect 24 was compared against the published checker's `CODE`.
  These are finite source-identity checks. The upstream theorem sources
  and descriptions remain linked in the matrix.
- **Wade549.** The existing fixture, named codec, physical/attempted
  step correspondence and source checkpoints apply to Wade's published
  549-state table. The checker and outer-loop audits certify local
  source properties and boundary cases. A global halting
  characterization for Wade549 is outside their scope. The catalogue
  also uses the notation, attempted-halt model, and observation
  interfaces already used by the halting and beeping catalogues.
  [Wade fixture](zfc-proof-search-fixture.md) ·
  [Fixture #6018](https://github.com/hiloopai/silmaril-lean/pull/6018) ·
  [Checker #6068](https://github.com/hiloopai/silmaril-lean/pull/6068) ·
  [Outer loop #6089](https://github.com/hiloopai/silmaril-lean/pull/6089) ·
  [Halting catalogue #6015](https://github.com/hiloopai/silmaril-lean/pull/6015) ·
  [Beeping catalogue #6107](https://github.com/hiloopai/silmaril-lean/pull/6107) ·
  [Notation #5948](https://github.com/hiloopai/silmaril-lean/pull/5948) ·
  [Time maximum #5986](https://github.com/hiloopai/silmaril-lean/pull/5986)

The finite prefix checks establish initialization and observation alignment
at those times. The mathematical predicates in the source references are
separate from their truth, and several listed reductions still have only
written arguments or partial validation. The catalogue gives no halting or
quasihalting verdict from a bounded run.

### Next proof slices

1. **Collatz17 hole-field macros.** Start with the exact blank
   configuration `C(1,1,1)`. Prove the even and odd first-return
   formulas for `C(n,v,K)` and the reset formula for `v=1`, with
   no arithmetic beeps and exactly `n` reset exits. Lift these through
   the existing shortcut-to-ordinary Collatz bridge to a full
   infinite-beeping equivalence and the triangular counterexample count.
2. **ZF192 physical replay bridge.** Prove the all-prefix simulation
   between the indexed physical view and the upstream `BinaryTape.TMN`
   literal, using the 384-row match and preserving the action into 192.
   Transport the exact theorem with its stated calibration assumptions.
   Leave any subsequent interpretation of the named ZF theory in
   Silmaril to a separate logic bridge.
3. **Weak Erdős beeping pair.** Compare the four-state marked-transition
   table to the five-state variant, proving that the D detour returns
   with the same tape and control as the marked C/0 transition. Prove
   the needed adjacent-blank invariant and account for the extra attempts
   before relating eventual silence.
4. **Brocard startup.** Check the state renumbering after removal of
   the 28-state table's initial state and relate the two blank starts.
   A prefix simulation can then transport the 28-state result to the
   exact 27-state table.

### Reproduce

```sh
lake build --wfail +Silmaril.Computability.BusyBeaver.Cryptids.Examples \
  +Silmaril.Calculi.BusyBeaver.BinaryLambda.Cryptids.Examples
sha256sum data/busy-beaver/cryptids/*.tm data/busy-beaver/cryptids/hydra9-variants.txt
```

The [regression module](../../../Silmaril/Computability/BusyBeaver/Cryptids/Examples.lean)
checks short notation dimensions, indexed and named round trips, malformed
indexed inputs, the Hydra attachment, and finite source-interpreter
checkpoints for ZF192 and Collatz17. It prints the new theorems' transitive
axioms. The binary lambda examples check lengths, closure, and codec round
trips. Rebuild after modifying an `include_str` input.
