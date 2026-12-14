# Running, checking and comparing Forth programs

[Forth project](README.md) · [Forsp](../forsp/README.md) · [Lisp](../lisp/README.md)

Choose the input and the observation you need. Stacks are top first.
Each shell block runs independently from the repository root with the
[pinned Lean toolchain](../../../lean-toolchain).
Names below are relative to `Silmaril.Calculi.Forth`.

| Task | Entry point |
| --- | --- |
| [Check integer text or choose a cell width](#check-integer-text) | `Concrete.interpret`, `Typed.Integer.expand`, `Typed.Integer.check`, `Variants.Signed.interpret` |
| [Run words with memory and byte streams](#run-a-buffered-device) | `Variants.Device.parseWith`, `Variants.Indexed.compile` |
| [Define tokens and prove an equation](#define-a-raw-dialect) | `RawLanguage.ofDictionary`, `Institution.Model.concrete` |
| [Compare programs on typed inputs](#choose-the-inputs-of-an-equation) | `TypedInstitution.Dialect.operational`, `TypedInstitution.Model.satisfaction` |

## Check integer text

The [batch compiler](../logic/forth.md#text-and-binding) assigns addresses
to definitions and private branch blocks. Two [optional checks](../../../Silmaril/Calculi/Forth/Typed/README.md#checking-concrete-programs)
use its output. Both take an input shape, empty by default. Both return
`none` on a parse error or rejection.

- `expand` builds a finite expansion of the calls, including both arms
  of each branch. Use the certificate's `denote` to compute without fuel.
  The default depth limit is the number of dictionary entries.
- `check` takes declared effects for the called addresses and checks
  their bodies together. This allows recursion. On a fitting input,
  execution can time out or return a stack of the inferred shape.

```sh
lake build --wfail +Silmaril.Calculi.Forth.Typed.Examples.Programs +Silmaril.Calculi.Forth.Variants.Defs
lake env lean -DwarningAsError=true --stdin <<'LEAN'
module
import Silmaril.Calculi.Forth.Typed.Examples.Programs
meta import Silmaril.Calculi.Forth.Typed.Examples.Programs
meta import Silmaril.Calculi.Forth.Variants.Defs
open Silmaril.Calculi.Forth Typed.Integer

def sq := ": sq dup * ; 12 sq"
#eval Concrete.interpret sq 6
#eval (expand sq).map fun c => (c.denote Examples.empty).val
#eval Variants.Signed.interpret 8 sq 6
#eval Concrete.interpret "8 2 /" 4
#eval (expand "8 2 /").isNone

#eval (check Examples.fact Examples.decls).map Checked.output
#eval Concrete.interpret Examples.fact 128
#eval (expand Examples.fact).isNone

example (s : String) (c : Expanded s []) (ys : List Int) :
    (∃ fuel, Concrete.interpret s fuel [] = .ok ys) ↔
      ys = (c.denote Examples.empty).val :=
  c.interpret_iff Examples.empty ys
LEAN
```

The square gives `ok [144]` and `some [144]` over integers, then
`ok [-112]` on eight-bit cells. Division gives `ok [4]`, yet the
expansion rejects it (`true`). The safe integer profile excludes
division and distinguishes numbers from comparison flags.

The [factorial declarations](../../../Silmaril/Calculi/Forth/Typed/Examples/Programs.lean)
give word 0 and private arms 1 and 2 the effect `num → num`.
The check gives `some [num]`, execution gives `ok [120]` and expansion
rejects the recursive call (`true`). The proof uses
[`Expanded.interpret_iff`](../../../Silmaril/Calculi/Forth/Typed/Integer/Thms.lean)
to characterize **all successful results** of certified integer text.
Recursive checking alone gives no termination guarantee.

### What changes with cell width?

The [signed interpreter](../../../Silmaril/Calculi/Forth/Variants/README.md#integer-and-machine-arithmetic)
uses the same compiled words. At width 8, 256 becomes zero, which can
change a branch or turn a divisor into zero. The integer certificate
above applies to `Concrete.interpret`.

- [`run_modular`](../../../Silmaril/Calculi/Forth/Variants/Thms.lean)
  compares the signed machine with a modular integer specification at
  each budget, including faults and timeout. For ordinary integers,
  `run_of_safe` requires a path check on division, comparisons and
  branch tests. Final cells agree modulo the chosen width.
- [`Signed.sat_iff_image`](../../../Silmaril/Calculi/Forth/Variants/Maps/Integer.lean)
  compares observations after mapping input and output cells to bit
  vectors. Equations and refinements of the modular model descend.
  Equality of the images can hide distinctions such as 0 versus 256.

## Run a buffered device

The [device dialect](../../../Silmaril/Calculi/Forth/Variants/README.md#buffered-memory-and-io)
adds `key`, `emit`, `!` and `@` to integer Forth. The heap and byte
streams are data supplied by the caller. Execution performs no host I/O.
Add `send` as an alias for `emit`, read one byte, store it at cell 0,
fetch it and send it.

```sh
lake build --wfail +Silmaril.Calculi.Forth.Variants.Device.Thms
lake env lean -DwarningAsError=true --stdin <<'LEAN'
module
import Silmaril.Calculi.Forth.Variants.Device.Thms
meta import Silmaril.Calculi.Forth.Variants.Device.Defs
open Silmaril.Calculi.Forth.Variants

def start : Device.Store := ⟨[], { heap := #[0], input := [65, 66] }⟩
def sendByte (suffix : String) :=
  (Device.parseWith (("send", .emit) :: Device.standard)
    ("key 0 ! 0 @ send " ++ suffix)).map fun p =>
    Indexed.view (Device.runIndexed p 24 start)

#eval sendByte ""
#eval sendByte "256 send"

example (p : Program Int Device.Op) (n : Nat) (st : Device.Store) :
    Indexed.view (Device.runIndexed p n st) = Device.run p n st :=
  Device.indexed_view p n st
LEAN
```

Both texts parse (`Except.ok`) and reach a terminal reply (`Sum.inl`).
Both leave heap `#[65]`, input `[66]` and output `#[65]`. The first
succeeds with an empty stack. The second faults with `invalidOperand`
and stack `[256]`. The rejected send retains its store, so the earlier
effects survive. A new vocabulary can change name resolution.
[`Device.lift_conservative`](../../../Silmaril/Calculi/Forth/Variants/Maps/Profiles.lean)
applies to lifting an **already compiled** integer program.

The proof compares the indexed and list machines at every budget.
[`indexed_exec_iff`](../../../Silmaril/Calculi/Forth/Variants/Device/Thms.lean)
relates terminal replies to the independent `Effects.Exec` rules.
For repeated runs, keep the image from `Indexed.compile p`. On
`.inr c`, [resume with the same dictionary](../../../Silmaril/Calculi/Forth/Variants/Device/Examples.lean)
and cursor `c`. [`runM_add`](../../../Silmaril/Calculi/Forth/Variants/Indexed/Thms.lean)
justifies splitting the budget without repeating effects.

## Define a raw dialect

Choose cell, name and opcode types. Decode each token to a literal,
call, primitive or branch. Here `some k` pushes a natural number and
`none` invokes the only primitive, which increments the top cell.
No dictionary entries are needed.

```sh
lake build --wfail +Silmaril.Calculi.Forth.Institution.Languages.Thms
lake env lean -DwarningAsError=true --stdin <<'LEAN'
module
import Silmaril.Calculi.Forth.Institution.Languages.Thms
meta import Silmaril.Calculi.Forth.Languages.Defs
open Silmaril.Calculi.Forth Institution

def bump : Unit → List Nat → Outcome Nat
  | _, [] => .error .underflow
  | _, x :: xs => .ok ((x + 1) :: xs)

abbrev tiny : RawLanguage :=
  RawLanguage.ofDictionary ⟨Nat, String, Unit⟩ (Option Nat)
    (fun t => match t with | some n => .lit n | none => .prim ())
    (fun _ => none) bump (· != 0)

#eval tiny.run 3 [some 41, none] [(7 : Nat)]
#eval tiny.run 1 [none] []

abbrev M := Model.concrete Presentation.sig tiny.model
example (k : Nat) :
    M.Sat legacy (.eq (tiny.lower [some k, none]) (tiny.lower [some (k + 1)])) :=
  Set.ext fun ⟨s, _⟩ =>
    (M.mem_legacy_iff_of_run (n := 3) (o := .ok ((k + 1) :: s)) rfl).trans
      (M.mem_legacy_iff_of_run (n := 2) rfl).symm
LEAN
```

The first run gives `some (.ok [42, 7])`. The second gives
`some (.error .underflow)`. Here the outer `none` would mean timeout.
The proof compares **every** input stack. Pushing `k` then incrementing
takes three steps including halt. Pushing `k + 1` takes two. The
[untyped institution](../../../Silmaril/Calculi/Forth/Institution/README.md)
uses `legacy` to record the input and either the whole output stack
or a fault tag. The costs are invisible.

To extend this example, choose the interface that fits the new words.

- For [named words](../logic/forth-languages.md), let the dictionary
  resolve ordinary bodies, native primitives and conditionals.
- For stateful or partial primitives, supply [control rules and a handler](../../../Silmaril/Calculi/Forth/Effects/README.md).
  `Effects.dispatch` exposes a request with the incoming store.
  `resume` consumes a reply. A fault carries its store. A request with
  no reply is blocked. [`runM_iff`](../../../Silmaril/Calculi/Forth/Effects/Thms.lean)
  compares bounded results with independent rules for the handler's
  reply relation. The support model must interpret `pure` as a singleton
  and bind as relational composition. Use [`Derives`](../../../Silmaril/Calculi/Forth/Effects/Success/Thms.lean)
  to decompose a successful run at its exact cost. [Dialect maps](../../../Silmaril/Calculi/Forth/Variants/Maps/Thms.lean)
  transport runs when lookup, flag tests and mapped handler effects agree.
- For stack checking, supply a [`Typed.Spec`](../../../Silmaril/Calculi/Forth/Typed/Defs.lean),
  a decision procedure for flag sorts and a [primitive profile selector](../../../Silmaril/Calculi/Forth/Typed/Check/Defs.lean).
  General safety needs a typed dictionary and primitives safe on every
  admitted shape. Types alone do not preserve the values in a stack tail.

## Choose the inputs of an equation

In the [untyped category](../../../Silmaril/Calculi/Forth/Institution/Thms.lean),
word lists compose by concatenation at one object. In the
[typed categories](../../../Silmaril/Calculi/Forth/TypedInstitution/README.md),
objects are stack shapes and only parallel arrows can be compared.
An equation requires equal behavior sets. Refinement `le f g` means
every observation of `f` occurs for `g`. A reduct composes the
signature map with the model's interpretation of public symbols
and retains the private dictionary.

In this [typed example](../../../Silmaril/Calculi/Forth/TypedInstitution/Examples/Defs.lean),
duplicate a flag and branch to a word that pushes 7 in either case.
On an input of shape `[flag]` this agrees with pushing 7 directly.
On the empty stack the duplicate underflows.

```sh
lake build --wfail +Silmaril.Calculi.Forth.TypedInstitution.Examples.Thms
lake env lean -DwarningAsError=true --stdin <<'LEAN'
module
import Silmaril.Calculi.Forth.TypedInstitution.Examples.Thms
open Silmaril.Calculi.Forth TypedInstitution TypedInstitution.Examples
open Typed.Examples (Kind)

example : concrete.Sat (Dialect.operational Kind) (translate link equation) :=
  (Model.satisfaction _ link concrete equation).mpr legal

example : ¬ linked.erase.Sat (Dialect.raw Kind) equation.erase :=
  unrestricted
LEAN
```

The first proof uses the [satisfaction law](../../../Silmaril/Calculi/Forth/TypedInstitution/Thms.lean)
to transport the equation along the signature map `link`.
The second refutes the erased equation on unrestricted inputs.
[`guarded_sat_iff`](../../../Silmaril/Calculi/Forth/TypedInstitution/Erasure/Thms.lean)
retains the same input restriction on both sides. In the
[finite-outcome observation](../../../Silmaril/Calculi/Forth/TypedInstitution/Examples/Thms.lean)
a diverging word can refine empty code because it contributes no pair.

### Which interpretations agree?

- [`HasType` and `Finite`](../../../Silmaril/Calculi/Forth/Typed/README.md)
  describe general and finitely expanded code. Finite inclusion is
  faithful. [`expandableIso`](../../../Silmaril/Calculi/Forth/TypedInstitution/Finite/Thms.lean)
  applies where every typed public arrow expands. A typed dictionary
  with strictly decreasing call ranks suffices.
- [`adequacyIso`](../../../Silmaril/Calculi/Forth/TypedInstitution/Machine/Thms.lean)
  identifies finite operational and denotational institutions for
  dialects with a typed dictionary and a matching pure handler.
  Each fitting input has a unique successful stack.
- A finite expansion folds in an ordinary monad. The
  [premonoidal interpretation](../../../Silmaril/Calculi/Forth/Premonoidal/README.md)
  frames prefix operations and keeps their execution order. Its Kleisli
  instance agrees with the typed fold for a lawful monad and a prefix
  handler. To descend to code arrows, meanings must be independent of
  the choice of derivation.
- For [unbounded execution](../../../Silmaril/Calculi/Forth/Denotation/README.md),
  an ordinary monadic instruction fold takes call meanings as inputs.
  Lawful complete Elgot iteration supplies meanings for recursive
  dictionaries. Weak interaction trees keep primitive requests open.

Continue with [recursive semantics and compilers](semantics.md) or
[Wasm interpreters and function exports](wasm.md).
