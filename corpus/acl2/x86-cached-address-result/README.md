# ACL2 8.7 cached-address result

The fixture uses ACL2 commit `bc6f4f49e81a0711214a8d91f0d06e0e084d2204`
with `X86ISA_EXEC=nil`. The exporter verifies the complete certified
`X86ISA::IA32E-LA-TO-PA/3` translation from `machine/paging.lisp` and
retains the unique branch testing the supplied `TLB-ENTRY`.

Lean checks the projected branch over all standard ACL2 objects.
A non-NIL entry returns
`(NIL (LOGAPP 12 linear-address entry) state)`, reusing the
checked total LOGAPP equation. An entry equal to NIL returns
the explicitly supplied miss result. The numeric entry zero is
true under the source IF. The equation preserves the input state
on the cached-result branch and uses ACL2's total bit arithmetic
on off-guard inputs.

The projection starts after lookup. Cache key construction,
lookup and update, and the result of the page walk remain
obligations for the complete translation equation. The six step
bindings remain external.

Run source checks, mutations, warning-strict Lean and the axiom
audit with

```sh
make check CHECK_TARGETS='+Silmaril.Logic.ACL2.X86Run.WithStep.CachedAddressResult.Tests'
```

Native reproduction uses the pinned certified SBCL checkout.
It evaluates only the projected branch using explicit inputs.

```sh
python3 -I tools/acl2-x86isa/check_cached_address_result.py \
  --checkout /path/to/acl2-8.7 --emit /tmp/cached-address-result.json
cmp /tmp/cached-address-result.json corpus/acl2/x86-cached-address-result/acl2-8.7.json
```
