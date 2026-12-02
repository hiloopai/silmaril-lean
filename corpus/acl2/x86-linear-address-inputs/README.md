# ACL2 8.7 linear address translation inputs

The fixture uses ACL2 commit `bc6f4f49e81a0711214a8d91f0d06e0e084d2204`
with `X86ISA_EXEC=nil`. Both logical wrapper definitions come from
`machine/paging.lisp`. The native exporter checks their complete
translated body digests against the pinned closure before retaining
their common input prefix.

The checked prefix uses the actual APP-VIEW reader. If its result
is true, the wrapper returns `(T 0 state)`. Otherwise the prefix
passes the signed low 48 bits of the address, the normalized access
kind, and the original state to the supplied continuation. The
exact normalization is `(LOGEXT 48 (LOGHEAD 48 address))`.
`:R`, `:W`, and `:X` are retained, and the logical default is
`:R`. The lexical binders and the order of the supplied call's
three arguments are checked against both source bodies.

`MEMBER-EQUAL` is checked on all standard ACL2 objects by recursion
on the cons tail. It returns the actual matching suffix. The input
prefix equation also holds over all standard objects, including
off-guard addresses, malformed access kinds, and bad record tails.
It reuses the total APP-VIEW reader and source-derived LOGEXT.

The continuation represents the remaining source lambda after the
normalized inputs. Address translation, cache state and the page
walk remain obligations for the full IA32E-LA-TO-PA equation.
The step frontier has six bindings.

Run source comparison, mutation tests, strict Lean and the axiom
audit with

```sh
make check CHECK_TARGETS='+Silmaril.Logic.ACL2.X86Run.WithStep.LinearAddressInputs.Tests'
```

To reproduce the observations, use the pinned certified SBCL
checkout. The supplied continuation returns its three arguments
so the observations cover the actual normalized inputs.

```sh
python3 -I tools/acl2-x86isa/check_linear_address_inputs.py \
  --checkout /path/to/acl2-8.7 --emit /tmp/linear-address-inputs.json
cmp /tmp/linear-address-inputs.json corpus/acl2/x86-linear-address-inputs/acl2-8.7.json
```
