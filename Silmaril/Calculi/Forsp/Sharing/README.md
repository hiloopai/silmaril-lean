# Forsp with observable stack and environment identity

Use this profile when `eq` can observe the cells returned by `env` or
`stack`. It shares the [core](../README.md) and the existing text reader.
The original `Reference.run` and `ForspSyntax.runFile` still materialize
fresh snapshots.

```lean
module
meta import Silmaril.Calculi.Forsp.Sharing.Text
open Silmaril.Calculi.Forsp

#eval match Sharing.runFile 9 "(env env eq print)" with
  | .ok ⟨.done st, _⟩ => st.world.output
  | _ => []
-- [Obj.sym "t"]
```

[Text](Text.lean) accepts the same reader macro modes and input stream as
`ForspSyntax.runFile`. [Sharing.run](Defs.lean) accepts reader trees.
The returned machine has a core `result` and allocation `roots`. On
`.more`, resume with `Sharing.drive extraFuel machine`, retaining both.

## Cell lifetime

A successful push allocates one ticket. Popping exposes the original
tail. Each binding allocates two tickets for the dotted key/value pair
and its enclosing list cell. Even if a value is unchanged, replacing
its cell gives it a new ticket. A true `cswap` rebuilds the top two
cells. A false `cswap` only removes the condition.

A thunk records the current binding tickets against its fresh closure
ID. Calling it saves the caller's tickets and loads the captured ones.
Return restores the caller's environment. The stack, allocation history
and effects survive a return. Symbol resolution, quote and value
application use the core machine. Primitive indices determine which
cells change, so aliases and shadowing work in the usual way.

A ticket consists of a block and an offset. On reflection the machine
reserves a block of pending addresses starting at `World.fresh`.
The block's base is fixed thereafter. This keeps reflected cells apart
from reader pairs, `cons` cells and closures. Reserving a whole block
can leave unused labels, including tickets for cells already popped.
Numeric labels describe identity and have no C address interpretation.

| Program | Printed value | Observation |
| --- | --- | --- |
| `(env env eq print)` | `t` | Same binding history |
| `(env 9 $x env cdr eq print)` | `t` | Extension retains the old tail |
| `((7 $x env) $f f f eq print)` | `()` | Separate local bindings with identical contents |
| `(1 stack stack cdr eq print)` | `t` | The earlier stack remains the tail |
| `(1 stack $s $x ^x stack ^s eq print)` | `()` | Re-pushing the same value creates a new cell |

## Guarantees and limits

Import [Sharing.Thms](Thms.lean) for the proofs. `env_env_eq_print`
certifies the motivating result. `Arena.address_seal`, `image_push`,
`image_repush`, `image_bind`, `image_env_env` and `image_stack_stack`
establish local sharing and freshness properties under their stated
image and ticket premises.

Erasing the roots retains all runtime objects and labels.
`run_sound` places that result in the existing `Within` semantics at
the same fuel budget. The [common relation](Spec.lean) admits the
reference replies and additional reflections with the same stored
objects, ordered bindings and strictly decreasing positive addresses
below the new fresh counter. This relation permits more sharing
patterns than the executable profile. `run_ordinary` proves exact
equality to the original result, including the fresh counter, if
neither reflective primitive is invoked. `drive_add` includes roots
in the equality for resumed runs.

Start with reader trees and retain the roots through suspension.
Hand-built closures or roots can lack a capture record or have
inconsistent tickets. An invalid spine image falls back to the
original fresh snapshot. `Checks.checkedTrace` checks that every
reflection on a completed trace has a valid image. Global preservation
of heap invariants and C equivalence are outside the theorems.
Allocation history and capture records are retained without collection.

The initial environment is the same ordered list of 17 safe bindings as
the [C interpreter](https://github.com/xorvoid/forsp/blob/8b81fba32cb1036170f268f0b9131eddfdfecb65/forsp.c)
with `USE_LOWLEVEL=0`. Stock C prepends `ptr-from-obj!`, `ptr-to-obj!`,
`ptr-write!`, `ptr-read!` and `ptr-state!`, in that order. Inspecting
the whole initial environment therefore differs from stock C. The
safe key checks, atomic fault stores, object I/O and wrapping arithmetic
of the original profile remain in effect.

## Checks

From the repository root, run

```sh
lake build --wfail +Silmaril.Calculi.Forsp.Sharing.Thms +Silmaril.Calculi.Forsp.Sharing.Checks
make check
```

[Checks](Checks.lean) tests identity, structure, suspension and faults.
To replay the identity and binding probes against safe C, use Bash with
Git, a C99 compiler and the pinned Lean toolchain.

```bash
set -euo pipefail
tmp=$(mktemp -d)
git clone -q https://github.com/xorvoid/forsp "$tmp/upstream"
git -C "$tmp/upstream" show 8b81fba32cb1036170f268f0b9131eddfdfecb65:forsp.c > "$tmp/original.c"
echo "76326dad40a25969c90054dcd97a50a908503c4409c29015f6a8248850bf32fc  $tmp/original.c" | sha256sum -c
sed 's/^#define USE_LOWLEVEL 1$/#define USE_LOWLEVEL 0/' "$tmp/original.c" > "$tmp/safe.c"
cc -std=c99 "$tmp/safe.c" -o "$tmp/forsp"
cat > "$tmp/Probes.lean" <<'LEAN'
module
meta import Silmaril.Calculi.Forsp.Sharing.Checks
open Silmaril.Calculi.Forsp.Sharing
#eval show IO Unit from do
  for text in Checks.cases.map Prod.fst ++ [Checks.inspectEnv] do
    let .ok ⟨.done st, _⟩ := runFile 2000 text | throw (IO.userError text)
    let lines := st.world.output.map fun
      | .sym name => name
      | .nil => "()"
      | _ => "unexpected object"
    IO.println (text ++ "\t" ++ String.intercalate "," lines)
LEAN
lake env lean "$tmp/Probes.lean" > "$tmp/probes.tsv"
while IFS=$'\t' read -r text expected; do
  printf '%s\n' "$text" > "$tmp/input.fp"
  actual=$("$tmp/forsp" "$tmp/input.fp" | paste -sd, -)
  [[ "$actual" == "$expected" ]] || { echo "Mismatch in $text"; exit 1; }
done < "$tmp/probes.tsv"
wc -l "$tmp/probes.tsv"
```
