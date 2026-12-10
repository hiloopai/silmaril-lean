# Logical one-byte ModR/M metadata

The certified `X86ISA::ONE-BYTE-OPCODE-MODR/M-P$INLINE/2` uses
ACL2 `EQUAL` on the supplied mode and integer zero. It selects the
64-bit table on equality and the 32-bit table for every other object.
Both translated unary wrappers pass the supplied opcode to `ACL2::AREF1`
unchanged. Their quoted alists contain the original header and exactly
one entry for each integer from 0 to 255, with a T or NIL cdr.
[Wrappers][wrappers] · [Certified bodies and observations][fixture]

`AREF1` looks up the first equal key and returns its entry's cdr.
The reserved `:HEADER` key and a NIL association select the default
stored in the header. In both pinned arrays that default is the symbol
`ACL2::X`, which is true in an ACL2 conditional. In particular, a
negative or too-large integer, a noninteger, or `:HEADER` yields
`ACL2::X`. A present entry with a NIL cdr yields NIL. The logical
read accepts arbitrary names, arrays and indices. Its equations reuse
the existing total `ASSOC-EQUAL`, and check the two-position recursion
of `ASSOC-KEYWORD`, including a missing value or an atomic tail.
[Logical array definitions][arrays] · [Lean equations][thms]

The compact Lean literals retain each quoted alist entry in source
order. The checker validates their exact structure and checks the
translated body hashes and signatures against the pinned closure.
The Lean lowerer resolves the quoted literals, lexical bindings and
each call by name and arity. The proofs check recursive equations for
the two associations and the nonrecursive equations through both array
wrappers to the public query. `query_of_missing` proves the exact
result when the index is outside the byte domain.
[Pinned closure][closure] · [Lean equations][thms]

## Frontier and verification

This installs only `X86ISA::ONE-BYTE-OPCODE-MODR/M-P$INLINE/2`, reducing
the external frontier from eight to seven. The step and run equations
and `X86-RUN-HALTED` retain their all-object domains and use those seven
supplied bindings. The scope is logical array metadata and lookup.
Raw ACL2 array storage and instruction execution are outside this slice.
[Exact Lean frontier][frontier]

Use the certified ACL2 8.7 checkout at
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204`, with `X86ISA_EXEC=nil`.
Native verification evaluates only the metadata query and reads of
small logical arrays. It checks the 256 byte results in each mode against
the quoted alist and exercises out-of-domain keys, other mode objects,
duplicate keys, NIL entries, and malformed alists. Lean checks the
off-guard query observations and the generic array-read cases.
[Certification instructions](acl2-x86isa.md#reproduce)

```sh
scratch=$(mktemp -d)
python3 -I tools/acl2-x86isa/check_opcode_modrm.py --checkout "$acl2_source" --emit "$scratch/first.json"
python3 -I tools/acl2-x86isa/check_opcode_modrm.py --checkout "$acl2_source" --emit "$scratch/second.json"
cmp "$scratch/first.json" "$scratch/second.json"
cmp "$scratch/first.json" corpus/acl2/x86-opcode-modrm/acl2-8.7.json
python3 -I tests/acl2/check_frontier_dependencies.py
PYTHONSAFEPATH=1 make check CHECK_TARGETS='+Silmaril.Logic.ACL2.X86Run.WithStep.Frontier.Tests +Silmaril.Logic.ACL2.X86Run.WithStep.Tests +Silmaril.Logic.ACL2.X86Step.Tests'
python3 -I tools/acl2-x86isa/check_closure_dependencies.py --lean
```

[wrappers]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/prefix-modrm-sib-decoding.lisp#L2178-L2209
[arrays]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/axioms.lisp#L13060-L13128
[fixture]: ../../../corpus/acl2/x86-opcode-modrm/acl2-8.7.json
[closure]: ../../../corpus/acl2/x86-dependencies/step-closure.json
[thms]: ../../../Silmaril/Logic/ACL2/X86Run/WithStep/OpcodeModrm/Thms.lean
[frontier]: ../../../Silmaril/Logic/ACL2/X86Run/WithStep/Frontier/Thms.lean
