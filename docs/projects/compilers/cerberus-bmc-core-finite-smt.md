# Lowered Core to finite-valuation RC11 SMT

`Silmaril.Cerberus.Bmc.CoreFiniteSmt.Defs` calls `CoreAdapter.lowerPreexec` on an
admitted typed Core expression. On success it compiles the returned
pre-execution using caller-supplied metadata and a caller-supplied list of
valuations. Lowering errors are returned unchanged.

`CoreFiniteSmt.sat_iff` states that the returned script has a model in Lean
exactly when some listed valuation has finite RF-selector and clock choices
passing the base witness checks and the ordinary checks of the pinned RC11
program. `CoreFiniteSmt.decode_of_holds` recovers such choices from the same
model at a passing listed valuation; the valuation need not be unique and is
not a variable in the script.

This composition does not derive a valuation enumeration, evaluate Core
operands or lower SSA, establish source realization, or claim equivalence to
an installed solver. The caller supplies the adapter facts, metadata, and
valuation list. See [finite valuations](cerberus-bmc-finite-valuations.md) for
the underlying script contract.

The regression lowers a typed conditional containing an atomic load and no
writer. The active-only list is unsatisfiable. A concrete model of the mixed
list decodes at the inactive valuation.

```sh
lake build --wfail +Silmaril.Cerberus.Bmc.CoreFiniteSmt.Tests \
  +Silmaril.Cerberus.Bmc.CoreFiniteSmt.Audits
```
