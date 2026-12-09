# Logical translation cache key

The ACL2 8.7 book `projects/x86isa/machine/tlb.lisp` generates
`TLB-KEY/9` with `FTY::DEFBITSTRUCT` and `TLB-KEY-FAST/9` with a
`MAKE-EVENT`. The latter's translated logical body calls the former in
the same formal order. Both bodies and the three field fixes are
checked against the pinned [step closure](../x86-dependencies/step-closure.json).

The Lean constructor in
`Silmaril.Logic.ACL2.X86Run.Status.TlbKey` packs WP, SMEP, SMAP, AC,
NXE, implicit-supervisor-access, R-W-X, CPL, and VPN from low to high.
The first six fields use the ACL2 bit fix, which maps precisely the
integer 1 to 1 and everything else to 0. R-W-X and CPL keep the low two
bits, and VPN keeps the low 36. The equations quantify over arbitrary
standard ACL2 objects and use the existing total LOGHEAD, LOGAPP, and
EQL semantics. The certified constructor accepts the entire two-bit
range even though the separate `GOOD-TLB-KEY-P` recognizer accepts only
access-mode codes 0 through 2.

Cache lookup, cache update, and page walking remain separate obligations.
The constructor equations concern the translated logical bodies. The
native execution optimization and guards are outside their scope.
The six external step bindings remain as listed in the checked frontier.

Run the focused check from the repository root.

```sh
PYTHONSAFEPATH=1 make check CHECK_TARGETS='+Silmaril.Logic.ACL2.X86Run.Status.TlbKey.Tests'
```

To reproduce the fixture with a pinned ACL2 8.7 SBCL checkout certified
with `X86ISA_EXEC=nil`, run the following commands.

```sh
python3 -I tools/acl2-x86isa/check_tlb_key.py --checkout "$ACL2_CHECKOUT" --emit /tmp/tlb-key.json
cmp /tmp/tlb-key.json corpus/acl2/x86-tlb-key/acl2-8.7.json
```
