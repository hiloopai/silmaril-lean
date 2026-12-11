# Tiktoken vocabulary fixtures

`Silmaril.Formats.Tokenization.Vocabulary.Tiktoken.Defs` exposes five mergeable
rows and two named special rows for each of `cl100k_base` and `o200k_base`.
Each checked parent catalog is a finite slice of the corresponding named
upstream vocabulary by source audit. The ordinary row ID is the original
mergeable rank, and each special row keeps its original marker and ID. [Lean fixtures][fixtures]

## Upstream facts and audit

The upstream repository is `openai/tiktoken` at tag `0.12.0`, commit
`97e49cbadd500b5cc9dbb51a486f0b42e6701bee`. The encoding constructors and
marker constants live in `tiktoken_ext/openai_public.py`. The loader in
`tiktoken/load.py` reads whitespace-separated base64 bytes and decimal ranks.
The Rust constructor in `src/lib.rs` inverts the byte-to-rank map to decode
ordinary tokens by their original IDs.
[Tag][tag] · [Encoding definitions][encodings] · [Loader][loader] · [Decoder construction][decoder]

| Encoding artifact | SHA-256 of the complete download |
| --- | --- |
| [`cl100k_base.tiktoken`][cl100k] | `223921b76ee99bde995b7ff738513eef100fb51d18c93597a113bcffe865b2a7` |
| [`o200k_base.tiktoken`][o200k] | `446a9538cb6c348e3516120d7c08b09f57c36495e2acfffe59a5bf8b0cfb1a2d` |

For a source audit, save the two linked artifacts to a scratch directory under
their filenames and use `sha256sum` to compare them with the table and the
constructors' `expected_hash` values. In that directory, extract the exact
byte sequences and source ranks with Python 3. Compare each printed pair with
the corresponding `Mergeable` entry in the fixture. [cl100k rows][ordinary] · [o200k rows][fixtures]

```python
from base64 import b64decode
from pathlib import Path

keys = [bytes.fromhex(key) for key in ("68", "6865", "e282", "ac", "e282ac")]
for name in ("cl100k_base", "o200k_base"):
    lines = Path(f"{name}.tiktoken").read_bytes().splitlines()
    rows = {
        b64decode(token, validate=True): int(rank)
        for token, rank in (line.split() for line in lines if line)
    }
    for key in keys:
        print(name, key.hex(" "), rows[key])
```

For special rows, read `ENDOFTEXT` and `ENDOFPROMPT` in each constructor's
`special_tokens` dictionary and resolve their strings at the top of
`tiktoken_ext/openai_public.py`. The pairs of IDs, in that order, are `100257`
and `100276` for `cl100k_base` and `199999` and `200018` for `o200k_base`.
The checked catalogs store the markers' UTF-8 bytes in the special namespace.
[Encoding definitions][encodings] · [cl100k specials][special]

The upstream repository publishes its source under the MIT license,
copyright 2022 OpenAI and Shantanu Jain. The license scope of the separately
hosted vocabulary artifacts remains unverified. The Lean files contain only
the selected factual rows. The source audit downloads the artifacts separately,
and Lean checking uses the bundled rows offline. [Upstream license][license]

## Selective imports for cl100k_base

Under `Silmaril.Formats.Tokenization.Vocabulary.Tiktoken.Cl100k`, `Index`
exports `manifest`, which records the pinned source commit, ordinary artifact
URL and SHA-256, special source path, and Lean module addresses. Its uniqueness
proof checks the concatenated sparse ID lists. The ordinary and special
`Defs` modules each compile a vocabulary from their own rows and export
`ids_eq` to check exact agreement with the corresponding manifest list. The
manifest covers exactly the five audited ordinary rows and two audited special
rows. Correspondence to the full artifacts and the digest are source-audited.
[Index][index] · [Ordinary][ordinary] · [Special][special]

Import `Cl100k.Ordinary.Defs` for `Ordinary.lookup_he`, or `Cl100k.Special.Defs`
for `Special.lookup_endoftext`. These closed lookup equations can be cited
directly. The ordinary consumer proves catalog membership and manifest ID
membership with the imported theorem. Its compile-time import check requires
the index and ordinary shard to be the only tiktoken fixture modules in the
loaded environment. [Selective consumer][consumer]

The compatibility header builds `cl100kParent` from the two lists in their
original order. The `cl100kOrdinary_included` and `cl100kSpecial_included`
theorems give row-preserving transport to that concrete catalog. The parent
examples use `Compiled.lookupNat?_eq_some_iff` and these inclusions to prove
the exact lookups for `he` and `<|endoftext|>`. A client that mentions the
concrete parent imports the assembled fixture. A module address in the index
only identifies where to import evidence. [Bridge][bridge] · [Parent examples][examples]

The lookup equations have the closed, monomorphic shape accepted by the
certificate registration seam in #6887. The fixture uses named theorems
available on main. The bounded manifest in #6899 and the emitter in #6907
describe contiguous wire groups. This manifest describes sparse selections,
with ordinary and special rows from different sources. The strict rank-file
reader in #6883 applies when a caller supplies ordinary wire bytes. The
bundled fixtures start from the audited decoded rows.
[#6887][certificates] · [#6899][multipart] · [#6907][emitter] · [#6883][reader]

## Lean checks

`Thms` proves that filtering to the two UTF-8 fragments and the end-of-text
marker preserves every retained ID and row in the corresponding checked
parent. The Lean inclusion ends at that parent. Correspondence with the
unbundled full upstream vocabulary rests on the source audit above.

`Examples` checks exact lookup of the shared ASCII prefix `h` and its extension
`he`, plus the namespaced special markers. The bytes `e2 82` and `ac` each fail
standalone UTF-8 decoding and concatenate to `€`. Both restrictions admit this
two-piece parse, and `Compiled.parse_embed` lifts it to the checked parents.
`locate_map` preserves the lexemes and half-open byte intervals `[9, 11)` and
`[11, 12)`. Both parents also admit a one-piece parse of `€`. These are witnesses
for a relational segmentation API with no priority between parses. The scope
is vocabulary and byte segmentation. Tiktoken's pre-tokenization, BPE merge
order, and special-token recognition policy are outside this model.

```sh
lake build --wfail +Silmaril.Formats.Tokenization.Vocabulary.Tiktoken.Cl100k.Index
lake build --wfail +Silmaril.Formats.Tokenization.Vocabulary.Tiktoken.Cl100k.Ordinary.Examples
lake build --wfail +Silmaril.Formats.Tokenization.Vocabulary.Tiktoken.Cl100k.Special.Defs
lake build --wfail +Silmaril.Formats.Tokenization.Vocabulary.Tiktoken.Examples
```

[tag]: https://github.com/openai/tiktoken/tree/0.12.0
[fixtures]: ../../../../Silmaril/Formats/Tokenization/Vocabulary/Tiktoken/Defs.lean
[index]: ../../../../Silmaril/Formats/Tokenization/Vocabulary/Tiktoken/Cl100k/Index.lean
[ordinary]: ../../../../Silmaril/Formats/Tokenization/Vocabulary/Tiktoken/Cl100k/Ordinary/Defs.lean
[special]: ../../../../Silmaril/Formats/Tokenization/Vocabulary/Tiktoken/Cl100k/Special/Defs.lean
[consumer]: ../../../../Silmaril/Formats/Tokenization/Vocabulary/Tiktoken/Cl100k/Ordinary/Examples.lean
[bridge]: ../../../../Silmaril/Formats/Tokenization/Vocabulary/Tiktoken/Thms.lean
[examples]: ../../../../Silmaril/Formats/Tokenization/Vocabulary/Tiktoken/Examples.lean
[certificates]: https://github.com/hiloopai/silmaril-lean/pull/6887
[multipart]: https://github.com/hiloopai/silmaril-lean/pull/6899
[emitter]: https://github.com/hiloopai/silmaril-lean/pull/6907
[reader]: https://github.com/hiloopai/silmaril-lean/pull/6883
[encodings]: https://github.com/openai/tiktoken/blob/97e49cbadd500b5cc9dbb51a486f0b42e6701bee/tiktoken_ext/openai_public.py
[loader]: https://github.com/openai/tiktoken/blob/97e49cbadd500b5cc9dbb51a486f0b42e6701bee/tiktoken/load.py#L160-L172
[decoder]: https://github.com/openai/tiktoken/blob/97e49cbadd500b5cc9dbb51a486f0b42e6701bee/src/lib.rs#L505-L506
[license]: https://github.com/openai/tiktoken/blob/97e49cbadd500b5cc9dbb51a486f0b42e6701bee/LICENSE
[cl100k]: https://openaipublic.blob.core.windows.net/encodings/cl100k_base.tiktoken
[o200k]: https://openaipublic.blob.core.windows.net/encodings/o200k_base.tiktoken
