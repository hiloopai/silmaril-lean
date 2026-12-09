# Remaining local inputs to the translation cache key

This projection follows the certified ACL2 8.7 translated lambda path
in `IA32E-LA-TO-PA`. The checker verifies the full parent identity
against the pinned closure and compares the ordered input expressions
and auxiliary translated bodies.

The composition derives all six locals supplied by the earlier
[address and flags proof](../x86-translation-key-inputs). WP is bit 16
of CR0 at control register index 0. SMEP and SMAP are bits 20 and 21
of CR4 at index 4. The local register bindings use N32 and N22,
respectively, and the generated CR4 projection has its own 26-bit
fix. The persistent implicit-supervisor reader provides the underlying
ACL2 truth value for both the Boolean bit and the CPL choice. The
other CPL branch takes the low two bits of the CS selector at index 1.
The access fix uses the translated MEMBER-EQUAL list containing
`:R`, `:W`, and `:X`, with `:R` as the fallback.

The resulting equation takes the incoming linear address, incoming
access object, persistent state, and the supplied miss result. It
composes all key inputs with the checked lookup and cached-address
result on standard ACL2 objects. The outer APP-VIEW branch, page walk
and cache update remain separate obligations. The six external step
bindings are unchanged.

Run the warning-strict check from the repository root.

```sh
PYTHONSAFEPATH=1 make check CHECK_TARGETS='+Silmaril.Logic.ACL2.X86Run.WithStep.TranslationRemainingInputs.Tests'
```

Reproduce the fixture from pinned ACL2 8.7 with SBCL and certificates
built with `X86ISA_EXEC=nil`.

```sh
python3 -I tools/acl2-x86isa/check_translation_remaining_inputs.py --checkout "$ACL2_CHECKOUT" --emit /tmp/translation-remaining-inputs.json
cmp /tmp/translation-remaining-inputs.json corpus/acl2/x86-translation-remaining-inputs/acl2-8.7.json
```
