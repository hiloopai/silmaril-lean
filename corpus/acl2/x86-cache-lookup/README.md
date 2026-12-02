# Logical translation cache lookup

This fixture pins the certified ACL2 8.7 logical bodies for
`HONS-EQUAL`, `HONS-ASSOC-EQUAL`, `HONS-GET`, `TLB`, and `TLB$A`.
It also checks the lookup and its result branch against the translated
body of `IA32E-LA-TO-PA`. The full parent digest is in the
[pinned closure](../x86-dependencies/step-closure.json). The export
checks the actual lexical bindings of the cache and entry before
projecting the continuation.

The Lean equation takes a supplied key and reads the persistent TLB
with the checked `XR` semantics. It takes the CDR of the first
matching cons entry. Non-cons entries are skipped, and an atomic tail
ends the search. A NIL entry result selects the supplied miss result.
Any non-NIL result, including numeric zero, uses the cached-address
equation with the original state. All equations quantify over
standard ACL2 objects, including malformed cache lists and records.

The equation supplies the local linear address, translation key and
miss result explicitly. The outer translation branch and address fix,
deriving the key inputs in `IA32E-LA-TO-PA`, updating the cache, and
the page walk remain separate proof obligations. The logical result
covers the persistent model. Fast-alist execution and live stobjs
are outside its scope.

Run the warning-strict check from the repository root.

```sh
PYTHONSAFEPATH=1 make check CHECK_TARGETS='+Silmaril.Logic.ACL2.X86Run.WithStep.CacheLookup.Tests'
```

Reproduce the fixture in the pinned ACL2 8.7 SBCL checkout certified
with `X86ISA_EXEC=nil`.

```sh
python3 -I tools/acl2-x86isa/check_cache_lookup.py --checkout "$ACL2_CHECKOUT" --emit /tmp/cache-lookup.json
cmp /tmp/cache-lookup.json corpus/acl2/x86-cache-lookup/acl2-8.7.json
```
