# Raw Bitcoin Base58

`Silmaril.Base58.encode : List UInt8 → String` and
`Silmaril.Base58.decode? : String → Option (List UInt8)` operate on raw payloads.
The codec uses the case-sensitive Bitcoin alphabet
`123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz`.

The encoder writes the unsigned big-endian magnitude with the shortest digit
sequence and adds one `1` for each leading `0x00` byte. A zero magnitude has
an empty digit sequence. Thus `[] ↔ ""`, `[0] ↔ "1"`, and `[0, 0, 1] ↔ "112"`.
The strict decoder accepts only characters in that alphabet. It rejects
whitespace at any position and counts each leading `1` as a separate payload
byte. Bitcoin Core's reference decoder permits surrounding ASCII whitespace.
The conversion uses arbitrary-precision `Nat` arithmetic and builds its result
in memory.

Import `Defs` for the executable API or `Thms` for the laws. The kernel checks
`decode?_encode` for every byte list, `decode?_eq_some_iff` for every string and
byte list, and `accepts_iff` for the encoder image. The prefix laws
`encode_zero_cons` and `decode?_one_append` specify the leading-zero behavior.
[Defs](../../../Silmaril/Formats/Base58/Defs.lean) · [Thms](../../../Silmaril/Formats/Base58/Thms.lean)

`Examples` checks selected upstream vectors in both directions and exercises
malformed input. The examples embed the data and run without reference downloads
once the pinned Lean dependencies are available.
[Examples](../../../Silmaril/Formats/Base58/Examples.lean)

```sh
lake build --wfail +Silmaril.Formats.Base58.Examples
make check CHECK_TARGETS='+Silmaril.Formats.Base58.Examples'
```

## References

- Satoshi Nakamoto and Manu Sporny, *The Base58 Encoding Scheme*, expired
  Internet-Draft revision 03, March 2021, §2 for the alphabet and §3 for the
  leading-zero convention. Text SHA-256
  `e088946f63981d185913df9ca2d72da1cef01e3a3ac99478dd80e953aed7a39b`.
  [Draft text](https://www.ietf.org/archive/id/draft-msporny-base58-03.txt)
- Bitcoin Core v28.0, commit `110183746150428e6385880c79f8c5733b1361ba`.
  The alphabet and raw encoder are in `base58.cpp` with SHA-256
  `358e623103e70f733d4b3f00a8fd118bf15adb9639acd6684fdfaeab02e2713f`.
  The examples transcribe selected pairs from `base58_encode_decode.json`
  with SHA-256 `73006fdb9d8337117bf330c1900974a1242f2e61fd6a1b77217328dbc4b72025`.
  The upstream MIT license has SHA-256
  `779d9beab4eef2340bb1e86e91f8f55dea9b0985a2d03fbcbb52bd713e091e1b`.
  [Implementation](https://github.com/bitcoin/bitcoin/blob/110183746150428e6385880c79f8c5733b1361ba/src/base58.cpp)
  · [Vectors](https://github.com/bitcoin/bitcoin/blob/110183746150428e6385880c79f8c5733b1361ba/src/test/data/base58_encode_decode.json)
  · [License](https://github.com/bitcoin/bitcoin/blob/110183746150428e6385880c79f8c5733b1361ba/COPYING)
  · [Local notice](../../../NOTICES/bitcoin-core/LICENSE.md)
