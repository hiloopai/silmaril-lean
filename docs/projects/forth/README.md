# Forth

[All projects](../README.md) · [Forsp](../forsp/README.md) · [Lisp](../lisp/README.md)

A Forth program is a sequence of words. The
[abstract machine](../../../Silmaril/Calculi/Forth/Defs.lean) takes an
alphabet of cells, names and primitives, a dictionary, a primitive
handler and a flag test. Dictionary entries can call one another
recursively. The [integer dialect](../logic/forth.md#text-and-binding)
compiles text to this machine using unbounded integers.

- [Dialects and stack checking](dialects.md) — Run signed and buffered
  device programs, define a dialect and prove typed equations.
- [Semantics and compilers](semantics.md) — Interpret recursive words,
  prove rewrites and trace what λSSA, λRTL and Forsp translations preserve.
- [Forth and WebAssembly](wasm.md) — Run text on a Core module or
  component, link a dictionary or use Wasm exports as primitives.

## Define and call a word

`: sq dup * ;` defines a word that duplicates the top cell and multiplies
the two copies. The last `sq` calls it. Stacks are shown top first.

Run from the repository root with the [pinned Lean toolchain](../../../lean-toolchain).

```sh
lake build --wfail +Silmaril.Calculi.Forth.Concrete.Thms
lake env lean -DwarningAsError=true --stdin <<'LEAN'
module
import Silmaril.Calculi.Forth.Concrete.Thms
meta import Silmaril.Calculi.Forth.Concrete.Defs
open Silmaril.Calculi.Forth Concrete

def square := ": sq dup * ; sq"
#eval interpret square 5 [7, 3]
#eval interpret square 4 [7, 3]
#eval interpret square 5 []

def compiled : Program := ⟨[(0, [.prim (.stack .dup), .prim .mul])], [.call 0]⟩
#guard (parse square).toOption == some compiled
example (x : Int) (xs : List Int) :
    Eval compiled.machine ⟨compiled.main, x :: xs, []⟩ (.ok (x * x :: xs)) :=
  eval_iff_run.mpr ⟨5, rfl⟩
LEAN
```

The first run gives `ok [49, 3]`. Five transitions cover the call, two
primitives, return and halt. Four give `timeout`. An empty input stack
gives `fault underflow`.

The guard tests that the text compiles to the displayed dictionary and
call. The proof establishes the stack effect of that compiled program
for every integer and every stack tail. It uses the independent
finite evaluation relation `Eval`.

## Models and translations

- [Execution](../../../Silmaril/Calculi/Forth/Thms.lean) relates `Eval`
  to the existence of a sufficient budget for a stack or a fault.
  [Text adequacy](../../../Silmaril/Calculi/Forth/Concrete/Thms.lean)
  characterizes success by parsing followed by `Eval`. See the
  [dialect guide and standard references](../logic/forth.md).
- [Three word languages](../logic/forth-languages.md) relate raw tokens,
  named words and explicit instructions by functors. [Machine maps](../../../Silmaril/Calculi/Forth/Maps/Thms.lean)
  commute with lookup, primitives and flag tests. In the
  [implementation lattice](../../../Silmaril/Calculi/Forth/Implementations/Thms.lean),
  budgeted approximations count faults and timeouts as refusal.
- [Forth in Forsp](../logic/forth-forsp.md) preserves and reflects finite
  outcomes and divergence for a finite dictionary and matching lookup,
  primitives and flag test. The translation using reference Forsp closures covers literals
  and nine stack words. It excludes the multiplication in `sq`.

[Compare stack effects in Forsp and Forth](../logic/forsp-forth.md#check-a-stack-effect).
The Forth-style readers in `ForspSyntax` run on the Forsp machine.
