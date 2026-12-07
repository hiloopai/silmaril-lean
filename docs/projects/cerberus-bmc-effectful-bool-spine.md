# Bounded Core Boolean let prefixes

`CoreBoolSpine.Effectful.lower` admits an effectful Boolean let prefix ending
in one conditional. Each arm must be pure or a single supported load, store,
or fence. The `view` keeps the source paths of both arms and projects the
prefix and condition to a pure Boolean let spine. `CoreBoolSpine.admit`
checks that projection and derives only its free keys, subject to the
caller's allowlist. The pre-execution generator supplies the usual ID
uniqueness check.

`plan_of_lower` ties the returned plan to admission and to both checked source
arm paths. For every action ID and valuation, `concrete_active_iff` relates
activation to local evaluation of the erased guard projection and selection
of an action at that source path. Its concrete premise supplies Boolean
values at the generated keys; no agreement with compiled local bindings or
assumption about action activation is needed.

`script`, `sat_iff`, and `decode_of_holds` search the generated Boolean carrier
exhaustively, using the original base and pinned ordinary RC11 checks, and
decode selectors and clocks from the same satisfying model. `decode_concrete`
combines this with concrete guard-path correspondence at the very valuation
chosen by decoding. Leaf action IDs
and labels, dependency candidates, and SMT metadata (event classifications,
location and value facts, and diagnostic inputs) remain caller inputs. Arm
syntax is checked, but its operands and concrete memory effects are not
evaluated. The result is not a whole Core execution or general SSA theorem,
and does not assert installed solver or enumerator parity.

```sh
lake build --wfail +Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.Tests \
  +Silmaril.Cerberus.Bmc.CoreBoolSpine.Tests
```
