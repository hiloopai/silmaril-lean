# Legacy standardized character encodings

`Silmaril.Formats.Charsets` decodes the legacy byte encodings that still carry text: the
ISO/IEC 8859 family, windows-1252, IBM EBCDIC code pages, UTF-EBCDIC and Shift_JIS. Every
mapping table is generated from a pinned public file whose SHA-256 is checked, and every charset
names the exact table and profile it follows; where two authorities disagree, both are
provided as separate profiles.

## Authorities

| Key | Source | Pin |
| --- | --- | --- |
| `unicode-mappings-iso8859` | Unicode `MAPPINGS/ISO8859/8859-N.TXT`, N = 1..11, 13..16 | per-file SHA-256 in `scripts/charsets/generate.py` |
| `unicode-mappings-microsoft-1998` | Unicode `MAPPINGS/VENDORS/MICSFT/WINDOWS/CP1252.TXT`, `CP932.TXT` (version 2.01, 1998) | SHA-256 `f607ae32…`, `c9bc0b0c…` |
| `unicode-mappings-shiftjis` | Unicode `MAPPINGS/OBSOLETE/EASTASIA/JIS/SHIFTJIS.TXT`, `JIS0208.TXT` (data of 1994) | SHA-256 `52d64673…`, `1c571870…` |
| `icu-79.1-ibm-mappings` | ICU `icu4c/source/data/mappings/ibm-<ccsid>_P100-*.ucm` (IBM CDRA tables) | commit `ddc6b66926bfac6036144ca9902992a0d6d50af9` (tag `release-79.1`) |
| `whatwg-encoding-7d2e3e0` | WHATWG Encoding Standard `index-windows-1252.txt`, `index-jis0208.txt`, Shift_JIS decoder §13.3.1 | commit `7d2e3e08e11f57ba1b080390b490d53648c6f69c` |
| `utr16-8` | Unicode Technical Report #16 UTF-EBCDIC, version 8 (Tables 1–4) | SHA-256 `6470689b1f2d7ba372dc18c5b4c6b48d328badf66cfd07a3af9d1d4100ffac21` |

All are in [references.bib](../../../references.bib); licenses and attributions are in
[NOTICES/legacy-charsets](../../../NOTICES/legacy-charsets/README.md). The Unicode Consortium keeps the
`MAPPINGS` directory for historical and archival purposes and points implementers to ICU and
WHATWG; the tables here are the published ones, not a statement of any platform's practice. The
ISO/IEC 8859 and JIS X 0208 standards themselves were not consulted.

The `Mapping` modules are generated, never edited:

```sh
python3 -I scripts/charsets/generate.py SOURCES --fetch   # download the pinned files into SOURCES
python3 -I scripts/charsets/generate.py SOURCES           # rewrite the Mapping modules
python3 -I scripts/charsets/generate.py SOURCES --check   # fail if a Mapping module is stale
```

Besides rendering, the generator cross-checks the sources: every 8859 table maps `00..9F` to
`U+0000..U+009F`; every IBM table maps all 256 bytes and none has decode-only entries;
Microsoft's `CP037.TXT` and `CP500.TXT` equal IBM's 037 and 500; each euro page differs from its
base page in one byte, `¤` → `€`; UTR #16 Tables 2 and 3 are inverse and agree with Table 4, and
Table 2 on `00..9F` is IBM-1047 with LF/NL swapped; `SHIFTJIS.TXT` agrees with the Shift-JIS
column of `JIS0208.TXT` and its single bytes are JIS X 0201; `CP932.TXT` and WHATWG
`index-jis0208` agree on every pointer. It prints the whole-table digests that
`ShiftJis.Tests` asserts.

## Modules

| Module | Contents |
| --- | --- |
| `Charsets.Core` | `Source`, `SingleByte` (256-entry table; `decodeByte`, `decode`, `encode`, `transcodeByte`, coverage checks), `CodewordDecoder` (variable-length `next`, whole-text `decode`, one-codeword `codeword`), `digest`. Lemmas: unique decoding of injective tables, totality, `encodeChar` inverse, the pigeonhole step for permutations of Latin-1 and `latin1Renaming : UInt8 ≃ UInt8`. |
| `Charsets.Iso8859` | `Part` (1–11, 13–16; no part 12), `table`, `decodeByte`, `decode`, `encode`. |
| `Charsets.Windows1252` | `microsoft` (five bytes undefined) and `whatwg` (total) profiles. |
| `Charsets.Ebcdic` | `CodePage` (037, 273, 277, 278, 280, 284, 285, 297, 500, 871, 1047, 1140–1149), `CorePage`, `toLatin1`, `ofLatin1`, `transcodeByte`; `latin1Perm` in `Thms`. |
| `Charsets.UtfEbcdic` | UTF-8-Mod `i8Encode`, Tables 2/3 (`ofI8`, `toI8`), strict `decoder`, `encode`, `shadowFlag`. |
| `Charsets.TextDecoder` | Adapters to `Silmaril.Formats.TextDecoder` and their laws (see below). |
| `Charsets.ShiftJis` | `Profile` (`jisX0208`, `windows31j`, `whatwg`), `pointer?`, strict `decoder p`, `decode`, `codeword`. |

`Charsets.TextDecoder` connects the catalog to the decoder foundation
([text-decoders](../../formats/text-decoders.md)) through generic constructors, not per-page
definitions:

| Constructor | Object |
| --- | --- |
| `SingleByte.toPCharDecoder`, `CodewordDecoder.toPCharDecoder` | `PCharDecoder` (source `UInt8`, resp. one codeword as `List UInt8`) |
| `SingleByte.toFixed`, `CodewordDecoder.toFixed` | `FixedDecoder UInt8 (Option Char)`, `FixedDecoder (List UInt8) (Option Char)` |
| `SingleByte.toByteTextDecoder`, `CodewordDecoder.toByteTextDecoder` | `ByteTextDecoder` |
| `SingleByte.toByteTextOrder`, `CodewordDecoder.toByteTextOrder` | `ByteTextOrder` (`PDec`) |
| `byteTextDecoders` | every charset and profile by name |

Its `Thms` prove:

* ISO/IEC 8859-1 is the foundation's Latin-1: `iso8859_1_eq_latin1Dec` (whole text, equal to
  `latin1Dec`) and `iso8859_1_toPCharDecoder` (equal to `totalToPartial.obj latin1CharDec`).
* Every 8859 part, both windows-1252 profiles and the Windows-31J and WHATWG Shift_JIS decoders
  extend `asciiDec` in `ByteTextOrder`. The JIS X 0208 profile and IBM037 do not.
* `InjOnDom` for every injective table; total tables are maximal; NUL and `U+0000..U+00FF`
  coverage of the EBCDIC pages.
* Category maps:
  * `SingleByte.latin1RenamingIso` and `SingleByte.latin1RenamingFixedIso` are isomorphisms
    between any two byte permutations of Latin-1.
  * Each core EBCDIC page has three scalar-preserving isomorphisms: `Ebcdic.latin1Iso` (to
    8859-1), `Ebcdic.latin1CharIso` (to `latin1CharDec`) and `Ebcdic.coreIso` (between two core
    pages). The lax version into `latin1Lax` is `Ebcdic.toLatin1Lax`.
  * `toNatChar X : X ⟶ natCharDec` renames *any* partial character decoder into code points.
    Its exact guard is `charCode`: a rejected input goes to `0x110000`, which `natChar` also
    rejects, so the renaming is strict. `toNatCharLax` is the lax (success-preserving) version.
    The instances are `UtfEbcdic.toNatChar` and `ShiftJis.toNatChar p`.

The `Tests` module evaluates these renamings on sample inputs.
The other modules do not import the foundation.

## Verified coverage

Kernel-checked (`decide +kernel`, linear in the table size) in the `Thms` modules:

| Charset | Facts |
| --- | --- |
| ISO/IEC 8859 | `00..9F` ↦ `U+0000..U+009F` in every part (proof); unassigned bytes exactly 8859-3: 7, 8859-6: 45, 8859-7: 3, 8859-8: 36, 8859-11: 8, all others total; every part injective; 8859-1 is the identity; 8859-15 differs from 8859-1 at 8 bytes. |
| windows-1252 | Microsoft undefined `81 8D 8F 90 9D`; WHATWG total, equal to Microsoft elsewhere, C1 controls at those five; 27 bytes differ from 8859-1. |
| EBCDIC | all 21 pages total and injective; NUL `00`, NEL `15`, LF `25`, space and digits identical in every page; the 11 core pages are permutations of Latin-1 (renaming total and invertible); euro pages differ at one byte (`9F`, or `5A` for 277/278); 037 vs 1047: 6 bytes; 037 vs 500: 7 bytes. |
| UTF-EBCDIC | Tables 2/3 inverse; Table 4 = computed shadow flags; single bytes = IBM-1047 except LF/NEL; differ from IBM037 at LF, NEL, `[`, `]`, `^`. |
| Shift_JIS | pointer arithmetic corners, invalid trails, single-byte rules per profile, WHATWG user-defined area bounds. |

Checked by evaluation (`#guard`) in the `Tests` modules:

* Shift_JIS: for each profile, the number and digest of all decoding one- and two-byte
  codewords equal the generator's, computed from the source files (7070, 7915, 9796); variant
  differences at `5C`, `7E`, `80`, `815F`, `8160`, `8161`, `817C`, `8191`, `81CA`, `8740`,
  `8754`, `ED40`, `FA40`, `F040`, `F9FC`; rejection of unassigned cells, invalid trails,
  truncation and trailing garbage; WHATWG labels.
* UTF-EBCDIC: encodings at every length boundary; round trip for all 1,112,064 scalar values;
  every decodable one- or two-byte input re-encodes to itself; rejection of stray trailing
  bytes, truncation, non-shortest forms, surrogates, values above `U+10FFFF` and 6-/7-byte leads.
* Single-byte charsets: representative characters per part/page (expected values read from the
  sources), NUL and controls, unassigned bytes failing whole texts, encoders, page variants.

## Residual gaps

* Decode-only for Shift_JIS (no encoder); no error-recovery (replacement-character) mode
  anywhere: every decoder is fatal.
* Shift_JIS table facts and the UTF-EBCDIC round trip are executable checks, not kernel
  theorems (the tables are built at run time from runs).
* The `jisX0208` profile decodes `00..1F` and `7F` as C0 controls and DEL; `SHIFTJIS.TXT` has no
  rows for them, so this is a stated profile choice.
* Not included: JIS X 0213 (Shift_JIS-2004), IBM-943, MacJapanese, EUC-JP, ISO-2022-JP; EBCDIC
  pages outside the Latin-1 family (e.g. 875, 1025, 1026, 424, 838, DBCS 930/939) and IBM-924;
  the ICU `swaplfnl` variants; the WHATWG indexes for ISO-8859-N (not cross-checked against the
  Unicode tables) and the other windows-125x pages.
