# Logical IA32E-LA-TO-PA cache key binder

The native exporter finds the `TLB-KEY` actual in the certified ACL2
8.7 translation of `IA32E-LA-TO-PA`. The checker validates the full
parent digest against the pinned closure and reuses the cache reader,
key and entry scope checks from the [lookup proof](../x86-cache-lookup).
It compares every constructor argument with the actual nine-field
application and checks the full local access-kind case, including
the keyword package and the NIL fallback.

The Lean proof uses the [constructor equations](../x86-tlb-key)
to supply the key to the checked lookup and cached-address result.
It quantifies over the local linear address, nine local inputs, state,
and miss result. The local R-W-X object is encoded as 0, 1, or 2 for
`:R`, `:W`, or `:X` and as NIL otherwise. The surrounding
translation fixes R-W-X before this binder. Its outer control and
fixes, the derivation of the field inputs, cache insertion, and the
page walk remain separate obligations. The six external step bindings
and step/run/halted theorem domains are unchanged.

Run the warning-strict check from the repository root.

```sh
PYTHONSAFEPATH=1 make check CHECK_TARGETS='+Silmaril.Logic.ACL2.X86Run.WithStep.CacheKeyBinder.Tests'
```

Reproduce the fixture in an ACL2 8.7 SBCL checkout certified with
`X86ISA_EXEC=nil`.

```sh
python3 -I tools/acl2-x86isa/check_cache_key_binder.py --checkout "$ACL2_CHECKOUT" --emit /tmp/cache-key-binder.json
cmp /tmp/cache-key-binder.json corpus/acl2/x86-cache-key-binder/acl2-8.7.json
```
