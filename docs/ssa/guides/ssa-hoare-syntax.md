# Annotate SSA programs and prove their contracts

Start with a [typed block](ssa-block-syntax.md) or an existing program.
Choose a [Hoare logic](../typed-hoare.md) for its input and output indices.
The annotation states a proposition. Lean still needs a proof.
For SSA model choices and their hypotheses, see the
[typed SSA and CSL guide](../hoare-instances.md).

**Neel Krishnaswami** developed the concurrent separation logic (CSL),
the standard heap model and the thread example below. The quotations,
builders and proofs relating the quoted programs to these APIs are new
Silmaril work.

## An ordinary program and two assertions

```lean
import Silmaril.SSA.BlockSyntax.Hoare
open scoped Silmaril.SSA.BlockSyntax
open Silmaril.Logic.Hoare.Typed

example {P : Program} (L : HoareLogic P) [WP L]
    {i : P.Input} {o : P.Output} (c : P.Code i o) (q : L.Post i o) :
    ssa_total%[L] {
      requires ssa_pre%[L, i] { wp L c q };
      c;
      ensures ssa_post%[L, i, o] { q }
    } := wp_valid
```

The assertion quotations check the indicated types. Use them on their own
or omit them when Lean can infer the types. A postcondition can mention
the original input. It need not be the same kind of assertion as the
precondition.

| Quotation | Ordinary Lean term |
| --- | --- |
| `ssa_partial%[L] { requires p; c; ensures q }` | `PartialCorrectness L p c q` |
| `ssa_total%[L] { requires p; c; ensures q }` | `TotalCorrectness L p c q` |
| `ssa_pre%[L, i] {p}` | `(p : L.Pre i)` |
| `ssa_post%[L, i, o] {q}` | `(q : L.Post i o)` |

All spellings are scoped, including the shorter `partial%` and `total%`.
The program `c` can itself be an `ssa%` quotation.
Select a registered logic with `logicFor P key`. Use `[L, i, o]` if the
code and assertions leave the indices ambiguous, for example `[L, (), ()]`
for `Program.plain`. The selected logic determines safety and the additional
`must` condition in total mode. A function specification needs a function
logic with its calling convention. The notation does not turn a fragment
assertion into an ABI contract.

## Share input names with the specification

In the `using` form the two assertions are builders. Like operations,
they take typed references to entry parameters. A builder with no operands
uses `()`. The body sees its own temporaries, but neither assertion sees
them. Use the logic's result type or exit predicate to describe the
returned value.

```lean
import Silmaril.SSA.BlockSyntax.Hoare
import Silmaril.SSA.BlockSyntax.Concurrent.Thms
import Silmaril.SSA.TypedHoare.Concurrent.Thms
open Silmaril.SSA.BlockSyntax
open Silmaril.SSA.TypedHoare.Concurrent (refined logic entry exit of_valid)
open SSA SSA.Nom SSA.Ref
open scoped ProdAlg

example {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type}
    [NomSepAlg 𝔸 W] {I : Model 𝔸 S W} (T : ThrModel I) [Nonempty T.Fml]
    (he : I.mach.Equivariant) (hw : NomSepAlg.W1 𝔸 W)
    (A : S.Ty) (P : CAssn T [A]) :
    ssa_partial%[logic (refined T)] using (Concurrent.backend T) {
      ^entry(%input : A) : A =>
        requires (entry P)();
        yield %input;
        ensures (fun y : Var [A] A =>
          exit (csl_return%[Fx.one] { returns .var y; owns P }))(%input)
    } :=
  of_valid _ he hw (Concurrent.yield_valid .z P Fx.one).forget le_rfl
```

To build an assertion separately, use
`ssa_refs%[b] (%x : A, %y : B) { f(%y, %x) }`. This applies the ordinary
Lean function `f` to the second and first references, in that order.
Its result may have any type. The named triple uses the same expansion
for both assertions and `ssa%` for the program.

## Resources and exits

- `csl%{}` is `SSA.Ref.Assn.emp`. A singleton `csl%{P}` is exactly `P`.
  `csl%{P, Q, F}` is `(P.star Q).star F`. Nest lists to specify grouping.
  Each item is a native assertion. Its own parameters and side conditions
  remain ordinary Lean arguments.
- `csl_return%[φ] { returns v; owns P, Q }` constructs a single-exit
  `LTyR.arr`. Its assertion is `(Assn.eqTop v).and (P.star Q).wk`.
  The pure value `v` and both resources use the entry context. Weakening
  makes room for the result at index zero. Recording an effect `φ` in
  the label does not prove any effect property.
- `Concurrent.backend T` constructs `CTm T Γ (.arr R) .reg`.
  A `yield` calls the exit label. A binding such as
  `() = Concurrent.join(%worker);` leaves all indices unchanged and
  executes the operation. `fork` takes two resource formulas and a
  capturing child region with a unit exit. See the
  [thread and lock builders](../../../Silmaril/SSA/BlockSyntax/Concurrent.lean).

## Join an existing worker

Use `csl_open_partial%` or `csl_open_total%` for a thread that may already
own tokens. Both support the named and ordinary forms. They construct
`CValidReg post code pre` and `CValidRegT post code pre`, respectively.

```lean
import Silmaril.SSA.BlockSyntax.Open
open Silmaril.SSA.BlockSyntax
open SSA SSA.Nom SSA.Ref
open scoped ProdAlg

example {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type}
    [NomSepAlg 𝔸 W] {I : Model 𝔸 S W} (T : ThrModel I)
    (hw : NomSepAlg.W1 𝔸 W) (A : S.Ty)
    (Q : FmlIn T [.base T.tid, A]) (F : CAssn T [.base T.tid, A]) :
    csl_open_partial% using (Concurrent.backend T) {
      ^wait(%worker : .base T.tid, %saved : A) : A =>
        requires (fun t => csl%{handle (.var t) Q, F})(%worker);
        () = Concurrent.join(%worker);
        yield %saved;
        ensures (fun v => csl_return%[Fx.one] { returns .var v; owns Q.assn, F })(%saved)
    } :=
  Concurrent.join_yield hw .z (.s .z) Q F Fx.one
```

[Concurrent.join_yield](../../../Silmaril/SSA/BlockSyntax/Concurrent/Thms.lean)
consumes the handle, obtains the child's promised resource and preserves
the caller's frame. `join_yield_total` also requires an obligation token
and `Below` for the child's level relative to the caller and every held
lock level. Both use the resource support law `NomSepAlg.W1`.

Keep the open and scheduled judgments separate. The open total judgment
checks the obligations on exit against the postcondition. The
[open logic](../../../Silmaril/SSA/TypedHoare/Open/Thms.lean)
proves in `no_post_independent_must` that even an immediate return
can distinguish this from a post-independent termination test.

A [scheduled root](../../../Silmaril/SSA/TypedHoare/Concurrent/Thms.lean)
starts with no handles and obligation token `obs(⊤, ∅)`. In particular,
`entry emp` accepts **no** starting state. To start with an empty owned
heap, use `obsA T Γ ⊤ ∅`. Total closure also requires discharge of the
root's obligations at every permitted exit. The root postcondition
describes a subpart of the final heap.

To start from a state assertion `H`, use
`entry csl%{obsA T Γ ⊤ ∅, liftA T H}`.
[Concurrent.entry_lift](../../../Silmaril/SSA/BlockSyntax/CSL/Entry.lean)
proves this accepts exactly the pairs `(γ, w)` with `w ∈ H.sat γ`.
`mem_entry_obs_star` characterizes arbitrary thread assertions beside
the root token, and `entry_emp` proves the bare `emp` case.

## A checked heap handoff

```lean
import Silmaril.SSA.BlockSyntax.CSL.Thms
open Silmaril.SSA.BlockSyntax
open Silmaril.SSA.TypedHoare.Concurrent (refined model entry exit)
open Silmaril.Logic.Hoare.Typed

private noncomputable abbrev F := refined (SSA.Std.thr ℕ)

example :
    ssa_total%[logicFor F.program (model F)] {
      requires entry (Cell.before ℕ);
      Cell.program ℕ;
      ensures exit (Cell.after ℕ)
    } := Cell.total ℕ
```

Read [Cell.program](../../../Silmaril/SSA/BlockSyntax/CSL/Defs.lean)
to see the whole quoted block. It allocates a cell containing 0, lends
it to a child that writes 1, joins the child, reads the cell, frees it
and returns the value. The child captures `%cell`. The store and free
have unused unit results. Both operations remain in the program.

[Cell.program_eq](../../../Silmaril/SSA/BlockSyntax/CSL/Thms.lean)
identifies the term with Krishnaswami's `Std.prog1`. `Cell.open_valid`
uses his derivation. `Cell.total` and `Cell.total_ra` reuse the
[typed handoff proofs](../../../Silmaril/SSA/TypedHoare/Examples.lean)
for the standard scheduler and the release/acquire model, respectively.
The same annotation has separate proofs in the two models.
`Cell.initial` witnesses the starting condition. For the standard
scheduler `Cell.has_exit` gives an exit beside any ambient heap, and
`Cell.reject_empty` refutes the well-typed partial triple with the same
inputs and an empty postcondition.

## Check and trace the proofs

```sh
m=Silmaril.SSA.BlockSyntax.CSL.Checks
lake build --wfail +$m
make check CHECK_TARGETS=+$m
lake env leanchecker --fresh $m
```

[Generic checks](../../../Silmaril/SSA/BlockSyntax/HoareChecks.lean) and
[CSL checks](../../../Silmaril/SSA/BlockSyntax/CSL/Checks.lean) include
expected type and scope errors and uses of open and scheduled weakest
preconditions. The generic macros require neither a CSL model nor a
weakest precondition instance.

For the original `lean/SSA/Ref/Assn.lean`, `Conc/Term.lean`,
`Conc/Thread.lean`, `Conc/ThreadTot.lean` and `Std/Example.lean`, see
[Neel Krishnaswami, *ssa-v2*](../../../NOTICES/KrishnaswamiSSA/README.md)
at `80df7eaef18731316a51ccf036a32b6eb662b033`. The
[block syntax guide](ssa-block-syntax.md#scope-and-sources) credits VeIR
and explains the limits of the MLIR-style notation.
