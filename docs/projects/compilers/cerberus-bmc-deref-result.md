# Pointer validity and a return beside UB043

The [escaped-local probe](../../../tests/cerberus/fixtures/escaped-local.c) is
not the initialized-global lifetime probe. The local pointer slot outlives
`x`, but contains `&x` after the scope's `Kill`. At the actual dereference,
translated Core loads the pointer slot, destructs the specified pointer,
runs `PtrValidForDeref`, then produces `PEundef(UB043…)` when that result
is false. Raw handles pointer validity using the dead-allocation set and
ends with UB when evaluating `PEundef` (see `step` in
[`Core/Dynamics.lean`](../../../Silmaril/Raw/Cerberus/Core/Dynamics.lean)).
This identifies the relevant source guards, not a full decoded Raw run of
this new procedure.

On the unmodified Cerberus pin, debug output exposed these translated
occurrences and pre-enumeration model readings:

| UID | AID | Role | Relevant observation |
| --- | --- | --- | --- |
| 137 | 5 | `Kill x` | Guard true; provenance 2 |
| 149 | 6 | Load pointer slot | The specified copied pointer has provenance 2 |
| 155 | 7 | `PtrValidForDeref` | Guard true; provenance 2; `hb(7,5)` false; lifetime result false |
| 165 | 8 | final signed-int `Load` | Guard true; its operand is the selected `PEundef` term, interpreted as `null_pnvi` in this model |
| 169, 263 | 9, 10 | pointer-slot kills | Provenance 1; AID 9 is active and `hb(7,9)` is true; AID 10 is inactive |

The `PtrValidForDeref` assertion is an equality that **binds** a Boolean to
`not (or invalid)` over the three kills. The richer `_495_514!85` Boolean
conjoins that result with address/provenance checks. The resulting pointer
`_497_515!86` selects `undef_162!97`, not the pointer tested by the Memop.
BMC lowers `PEundef` to a fresh term in the ordinary bindings and separately
emits a false VC with its UB diagnostic, guarded by the source branch.
The original enumerator reported one consistent execution, zero races,
and `specified_Int 1`; the later VC check reported
`UB043_indirection_invalid_value` at line 4. Thus an extracted integer is
not evidence of a defined Raw return. The printed model is diagnostic
corroboration, not an AST-identity receipt or proof about the later VC model.

[`Deref.binding_false_iff`](../../../Silmaril/Cerberus/Bmc/InitializedLifetime/Deref/Thms.lean)
reuses the existing singleton-provenance lifetime test to characterize
when this equality is satisfied with result **false**, given evaluated
Memop/kill facts. The regression checks the observed kill partition and
rejects a true result with those same facts. It also varies the address
without changing provenance, and tests the forward-HB direction.

The next useful semantic link is the guarded choice from the real Memop
bound Boolean to the actual `PEundef` branch and its *own* body VC. That
requires independent identity of the tested pointer, the selected branch,
and the fresh result used by Load 8; four return equalities alone cannot
supply it. No `Prepared` admission, new queue observer, or typed-Z3 proof
transport is part of this slice.

## Reproduce

Use the unmodified Cerberus pin `b3e11ea334e95359907d4abf9194f0e7fedc6c6a`.
From a scratch directory, with `CERB_INSTALL_PREFIX` set to its built
installation and `checkout` to its source, run:

```sh
"$CERB_INSTALL_PREFIX/bin/cerberus-bmc" --nolibc --bmc=true --bmc-mode=c \
  --bmc_conc=true --bmc_fn=read_g --bmc_max_depth=8 --bmc_all_execs=true \
  --bmc_output_model=false --bmc_debug=7 --bmc-cat="$checkout/runtime/bmc/rc11.cat" \
  /path/to/escaped-local.c > replay.stdout 2> replay.stderr
lake build --no-cache --wfail +tests.cerberus.BmcDerefLifetime
```
