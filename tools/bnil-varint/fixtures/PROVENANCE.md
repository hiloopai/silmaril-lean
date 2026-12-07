# Pinned varint fixture

`varint` is the supplied 9,632-byte, statically linked x86-64 SysV ELF. It
contains a verbatim excerpt of SQLite 3.50.4 and a small test wrapper. The
fixture receipt identifies the SQLite source as public domain and the
surrounding wrapper and build support as MIT-licensed. The receipt records GCC
13.3.0, GNU ld 2.42 and optimization level `-O2`. The SQLite amalgamation used
for the excerpt has SHA-256
`e3f5d6901e7492af4a1fc8c4d745cae84c264942524c3fbfc02b82a5ca8818c8`.
[SQLite 3.50.4](https://www.sqlite.org/releaselog/3_50_4.html) ·
[SQLite public-domain dedication](https://www.sqlite.org/copyright.html)

`varint.json` is the 49,942-byte Binary Ninja Commercial 6.0.10905 export
of the ELF's `sqlite3PutVarint`, `putVarint64`, `sqlite3GetVarint`, and
`sqlite3VarintLen` at LLIL, MLIL SSA, and HLIL SSA. The SSA exports have
explicit CFG edges and predecessor-keyed phis. The HLIL export already
expresses structured control constructs as CFG edges. The JSON also records
the ELF digest and x86 register slice metadata.

| Artifact | SHA-256 |
| --- | --- |
| `varint` | `d2c0256ca3ee2e1136f6e2e6e3c7be7578bf191cccbe911eb28eb71175782cfc` |
| `varint.json` | `acbff2b0c61883347591d1f514992ba900bd3f180b25e06c16fc8632fcd28ac4` |

Replay checks both files against `SHA256SUMS`. It interprets the preserved
lift and treats the ELF as provenance data. A fresh lift would require the
licensed SDK. Exact backend pins:

- Sail 0.20.0 at `ocamlPackages.sail` in nixpkgs
  `b6018f87da91d19d0ab4cf979885689b469cdd41`. Z3 for Sail's typechecker is
  available from the same nixpkgs revision. [nixpkgs pin](https://github.com/NixOS/nixpkgs/tree/b6018f87da91d19d0ab4cf979885689b469cdd41)
- VeIR `e1680c0413286d7d85b54c48359bd498d6b6bbf1` using its Lean
  `v4.37.0-rc1`. [VeIR pin](https://github.com/opencompl/veir/tree/e1680c0413286d7d85b54c48359bd498d6b6bbf1)
