# Source-local address and flag inputs to the translation cache key

The exporter locates the key binder in the certified ACL2 8.7 logical
translation of `IA32E-LA-TO-PA`. The checker follows the translated
lambda path, verifies state forwarding, and checks the order and
expressions of the selected local inputs. The complete parent digest
and auxiliary reader and bitfield digests match the
[pinned closure](../x86-dependencies/step-closure.json).

The Lean equation starts from the incoming linear-address object. It
takes its low 48 bits and sign-extends them to obtain the local address.
VPN is the high 36 bits of that local address's unsigned 48-bit
projection. AC is bit 18 of the fixed 32-bit persistent RFLAGS value.
NXE is bit 11 of the fixed 12-bit value obtained from MSRI at the
certified IA32_EFER index 0. The equation feeds those three fields and
the normalized address into the checked [key binder](../x86-cache-key-binder),
including its lookup and cached-result equation. The projected
continuation uses that checked evaluator directly.

The remaining local inputs are WP (from fixed CR0), SMEP and SMAP
(from fixed CR4), the implicit supervisor bit, the local access kind,
and the selected CPL. The source derives CPL from CS.RPL with the
implicit supervisor branch selecting zero. The earlier access-kind
fix and outer translation control remain open. The miss result is
explicit, leaving cache insertion and the page walk as separate
obligations. The equation holds over all standard ACL2 objects and
leaves the six external step bindings unchanged.

Run the warning-strict check from the repository root.

```sh
PYTHONSAFEPATH=1 make check CHECK_TARGETS='+Silmaril.Logic.ACL2.X86Run.WithStep.TranslationKeyInputs.Tests'
```

Reproduce the fixture from pinned ACL2 8.7 with SBCL and certificates
built with `X86ISA_EXEC=nil`.

```sh
python3 -I tools/acl2-x86isa/check_translation_key_inputs.py --checkout "$ACL2_CHECKOUT" --emit /tmp/translation-key-inputs.json
cmp /tmp/translation-key-inputs.json corpus/acl2/x86-translation-key-inputs/acl2-8.7.json
```
