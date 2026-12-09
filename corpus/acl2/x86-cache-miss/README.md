# Logical translation cache-miss continuation

This fixture projects the original TLB-entry binder in the certified
ACL2 8.7 translation of `IA32E-LA-TO-PA`. The checker verifies the
parent digest and declaration signatures against the
[pinned closure](../x86-dependencies/step-closure.json). It checks the
actual call to `IA32E-LA-TO-PA-WITHOUT-TLB`, the three ordered
`MV-NTH` projections, the flag branch, and both result lists.

The Lean equation takes the local address and access kind, the
constructed key, the original state, and explicit walk and insertion
functions. A non-NIL flag returns the flag, physical value, and walk
state. With a NIL flag the insertion receives the pre-walk cache
extended by a new key/page pair and the state returned by the walk.
The page comes from the translated `LOGTAIL 12`. The result uses
the insertion's state. `HONS-ACONS` has its checked logical cons
equation, and the `MV-NTH` projection is total on arbitrary objects.
A cache hit follows the prior checked result and returns the original
state. Numeric zero counts as non-NIL in either branch test.

The native observations supply the walk result and use CONS as the
explicit insertion function, so the returned pair exhibits both
insertion arguments. The equations cover arbitrary standard ACL2
objects. The outer translation and construction of the local inputs,
the walk itself, and the real persistent TLB update remain outside
this proof. The six external step bindings remain unchanged.

Run the warning-strict check from the repository root.

```sh
PYTHONSAFEPATH=1 make check CHECK_TARGETS='+Silmaril.Logic.ACL2.X86Run.WithStep.CacheMiss.Tests'
```

Reproduce the fixture with a pinned ACL2 8.7 SBCL checkout and
certificates built with `X86ISA_EXEC=nil`.

```sh
python3 -I tools/acl2-x86isa/check_cache_miss.py --checkout "$ACL2_CHECKOUT" --emit /tmp/cache-miss.json
cmp /tmp/cache-miss.json corpus/acl2/x86-cache-miss/acl2-8.7.json
```
