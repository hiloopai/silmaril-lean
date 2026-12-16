# What survives a change of Forth interpreter or compiler?

[Forth](README.md) · [Dialects and stack checking](dialects.md) · [Wasm interpreters](wasm.md)

Choose the observation before proving a rewrite. For example, if `absent`
has no definition, `absent` and `9 absent` give the same fault tag.
Only the second leaves the extra 9 on the stack. The
[projected equation](../../../Silmaril/Calculi/Forth/ForspBridge/Institution/Examples.lean)
holds even though the full replies differ.

Each shell block runs from the repository root with the
[pinned Lean toolchain](../../../lean-toolchain). Stacks are top first.

## Interpret a recursive dictionary

The [open machine](../../../Silmaril/Calculi/Forth/Effects/README.md)
exposes a primitive with its stack and world. A reply can change both,
even on failure. Return frames stay private. This makes it possible to
interpret a call separately and resume the caller on success.

| What you supply | What you can prove |
| --- | --- |
| Primitive and call meanings in a lawful monad | [`block_append`](../../../Silmaril/Calculi/Forth/Denotation/Instructions/Thms.lean) splits the structural fold at any word boundary. The suffix receives the successful store. Faults propagate unchanged. |
| Dictionary, primitive handler and lawful complete Elgot iteration | [`code_block`, `code_append`](../../../Silmaril/Calculi/Forth/Denotation/Composition/Thms.lean) recover the fold and composition for mutually recursive calls. `code` maps a store to `m (Reply A W)`. |
| An open request for each primitive | [`fold_tree`](../../../Silmaril/Calculi/Forth/Denotation/Tree/Thms.lean) recovers the chosen interpretation from a weak interaction tree. A change of monad commutes with recursion when it preserves pure, bind and the chosen iteration. |
| An arbitrary relation of allowed replies | [Path equivalences](../../../Silmaril/Calculi/Forth/Denotation/Paths/Thms.lean) identify tree returns, possible blocking and possible infinite execution with independent machine paths. [Powerset semantics](../../../Silmaril/Calculi/Forth/Denotation/Relational/Thms.lean) retains exactly the finite terminal replies. |

A request can admit no replies or infinitely many. Blocking, divergence
and return can all be possible from one input. Weak trees erase finite
silent delays. An empty set of terminal replies alone cannot distinguish
blocking from divergence.

### Prove a result for every initial world

This polling word branches on a primitive reply and can call itself.
Choose a handler that counts down in the world.

```sh
lake build --wfail +Silmaril.Calculi.Forth.Premonoidal.Recursive.Examples.Thms
lake env lean -DwarningAsError=true --stdin <<'LEAN'
module
import Silmaril.Calculi.Forth.Premonoidal.Recursive.Examples.Thms
meta import Silmaril.Calculi.Forth.Premonoidal.Recursive.Examples.Defs
open Silmaril.Calculi.Forth
open Denotation.Examples (rules poll)
open Premonoidal.Recursive.Examples (raw countdown_exec)

#eval (Effects.run rules (raw Id) 2 (poll 3)).isRight
#eval Effects.run rules (raw Id) 32 (poll 3)

example (w : Nat) :
    Effects.Exec rules (Effects.graph (raw Id)) (poll w) (.ok ⟨[true], 0⟩) :=
  (countdown_exec w _).mpr rfl
LEAN
```

Two steps leave a suspended machine (`true`). With 32 steps the run
returns `[true]` in world 0. The proof works for any starting counter
without choosing a common execution budget.

### Keep the untouched cells and the order of effects

A [premonoidal model](../../../Silmaril/Calculi/Forth/Premonoidal/README.md)
splits the stack at a declared prefix, runs its arrow once beside the
suffix and rejoins them. Branching uses distributivity over a coproduct.
Even words using disjoint operands may change a shared counter in
different orders. Framing alone gives no permission to exchange them.

- A finite typing derivation folds directly. In a Kleisli category this
  agrees with the ordinary monadic fold for a prefix handler. To assign
  an arrow to code, prove that derivations at the same endpoints agree.
- For recursive code, [`closed`](../../../Silmaril/Calculi/Forth/Premonoidal/Recursive/Thms.lean)
  uses typed dictionary bodies, a possibly infinite coproduct of control
  points and an iterator. Strong Elgot Freyd strength gives external framing.
- [`Realizes` and `exec_iff`](../../../Silmaril/Calculi/Forth/Premonoidal/Recursive/Adequacy/Thms.lean)
  connect the typed arrow to the machine. On fitting inputs the raw handler
  must agree with the stateful prefix handler on **every** suffix,
  restoring it and returning only successes. Replies can still be absent.
  In powersets the comparison retains the whole stack and world.
  [`names_least`](../../../Silmaril/Calculi/Forth/Premonoidal/Recursive/Solutions/Powerset/Thms.lean)
  gives the least solution of the dictionary equations.
  `exec_iff_all_solutions` picks out just those replies admitted by
  every solution. For a word that only calls itself, the equation
  admits any meaning and the least solution has no replies.
  [General Elgot iteration](../../../Silmaril/Calculi/Forth/Premonoidal/README.md#which-dictionary-solution)
  selects a solution without asserting leastness or uniqueness.

## Turn equations into program arrows

The [syntax categories](dialects.md#choose-the-inputs-of-an-equation)
compose by concatenation. For a semantic quotient, specify an alphabet
and laws. In [`Specification.CodeCategory`](../../../Silmaril/Calculi/Forth/Institution/README.md#programs-modulo-a-dialects-laws),
finite-reply or open-trace arrows are equal exactly when **every** model
of the laws satisfies the equation. Refinement is inclusion in every
such model. Exhibit a model to avoid vacuous entailment. Other views
require a congruence proof for this characterization. A projection
preserves satisfaction but can lose distinctions.

Choose the comparison that fits the interpreter.

- [Indexed dialects](../../../Silmaril/Calculi/Forth/Variants/Semantics/Thms.lean)
  transport finite observations through exact support for pure and bind.
  [`powersetIso`](../../../Silmaril/Calculi/Forth/Variants/Semantics/Powerset.lean)
  gives an institution isomorphism for the powerset monad, which can
  represent any reply relation. Transport between concrete dialects
  needs coverage of the target inputs. An injective encoding of full
  observations suffices for reflection.
- [Typed open adequacy](../../../Silmaril/Calculi/Forth/TypedInstitution/Open/Thms.lean)
  gives an institution isomorphism between finite operational replies and
  relational arrows for a checked dictionary and a primitive reply policy.
  Inputs have the prescribed shape in a live world. Success must preserve
  liveness and satisfy the output shape. Faults have their own postcondition.
  The arrow passes incoming faults through unchanged. [Erasure](dialects.md#choose-the-inputs-of-an-equation)
  needs the same input restriction for reflection.
- [Open trace equality](../../../Silmaril/Calculi/Forth/TypedInstitution/Open/Paths.lean)
  is agreement on legal inputs under all lawful complete Elgot handlers
  in a universe containing the request tree. Such handlers may explore
  replies outside the policy. Finite expansion rules out divergence.
  Enabling every reached request also rules out blocking.
- [Recursive typed prefix models](../../../Silmaril/Calculi/Forth/TypedInstitution/README.md#closed-recursive-prefix-models)
  use the fault-free realization above. The program functor extends
  the finite fold. `comparisonIso` identifies typed and raw computations
  at a common view. An iteration-preserving map to powersets gives
  `toOpen`, an institution morphism to the independent operational
  interpretation. For full possible replies, equations and refinements
  survive adding any suffix. Reflection needs an inhabited suffix shape.
  [Deleting the poll](../../../Silmaril/Calculi/Forth/TypedInstitution/Recursive/Examples/Thms.lean)
  keeps the result stack but can change the world, so refinement fails.

For [typed projections](../../../Silmaril/Calculi/Forth/TypedInstitution/README.md#projections-and-exact-encodings),
restrict to legal inputs **before** hiding the world. An exact image
for every parallel arrow and injectivity on reachable observations
suffice to reflect satisfaction. A stack-only equation can fail after
appending a word that reads the hidden counter.

## Compile finite Forth to λSSA

```sh
lake build --wfail +Silmaril.Calculi.Forth.ToSSA.Integer.Thms
lake env lean -DwarningAsError=true --stdin <<'LEAN'
module
import Silmaril.Calculi.Forth.ToSSA.Integer.Thms
meta import Silmaril.Calculi.Forth.ToSSA.Integer.Model
open Silmaril.Calculi.Forth

def sqText := ": sq dup * ; sq"
#eval Concrete.interpret sqText 5 [9, 3]
#eval ToSSA.Integer.run? sqText [9, 3]
#eval ToSSA.Integer.run? sqText []

example (xs ys : List Int) (h : ToSSA.Integer.run? sqText xs = some ys) :
    ∃ n, Concrete.interpret sqText n xs = .ok ys :=
  ToSSA.Integer.run_sound h
LEAN
```

Both runs return `[81, 3]`. The compiler rejects the empty input
(`none`). [`compile_correct`](../../../Silmaril/Calculi/Forth/ToSSA/Integer/Thms.lean)
covers every input of the accepted shape. The
[general compiler](../../../Silmaril/Calculi/Forth/ToSSA/README.md)
inlines a finite expansion, including both branch arms. Monadic
agreement needs pure literals and flag tests and compatible prefix
effects on every suffix. With matching exception handlers it preserves
and reflects exact faults too. [Lowering back](../../../Silmaril/Calculi/Forth/ToSSA/RoundTrip/Thms.lean)
characterizes finite successes with the packed result at exit zero.
That reverse handler uses `Option` and can lose fault tags.

For stateful words, [`ToSSA.Effectful`](../../../Silmaril/Calculi/Forth/ToSSA/Effectful/Thms.lean)
also requires the typed handler to encode raw replies with a chosen
fault report. The report and its effects must be independent of the
saved suffix. With exact support, `exec_iff` gives the image of the
independent finite executions. If the report can retain both tag and
final store, `full_exec_iff` reflects each reply. The
[metered example](../../../Silmaril/Calculi/Forth/ToSSA/Effectful/Examples/Thms.lean)
clears the whole stack on failure. `runM_agreement` needs at least
`f.cost + 1` transitions for the expansion `f`. Lawful complete Elgot
iteration gives agreement with the original dictionary and the handled
tree, still for the finitely expanded program.

To keep the error payload through **both** compilers, use
[`roundTrip_code`](../../../Silmaril/Calculi/Forth/ToSSA/Effectful/RoundTrip.lean)
with the minimal reverse handler and lawful Elgot iteration in both
`m` and `ExceptT E m`. Errors then propagate in the monad, outside
the reverse machine's replies. Neither round trip recovers the syntax.

## Compile recursive λSSA and λRTL to Forth

A positional port carries a label and payload. Link two stages before
compilation or append their Forth code.

```sh
lake build --wfail +Silmaril.Calculi.Forth.Control.Examples.Thms
lake env lean -DwarningAsError=true --stdin <<'LEAN'
module
import Silmaril.Calculi.Forth.Control.Examples.Thms
meta import Silmaril.Calculi.Forth.Control.Examples.Defs
meta import Silmaril.Calculi.ForspControlCategory.Ports.Defs
open Silmaril.Calculi.Forth.Control Examples
open Silmaril.Calculi.ForspControlCategory (link)

def stage := fun _ : Fin 1 => countdown
def arg : List (Cell Nat) := [.jump 0 (.atom 2)]
#eval execute (compile (link stage finish)) arg
#eval execute (compile stage ++ compile finish) arg
example : execute (compile (link stage finish)) arg =
    execute (compile stage ++ compile finish) arg :=
  linked.trans appended.symm
LEAN
```

Both exit at port 0 with payload `((0, 2), 42)` in world 13.
[The port compiler](../../../Silmaril/Calculi/Forth/Control/README.md)
is a faithful functor on program-definable **success relations** with
bounded exit labels. `compile_iff` needs a valid entry and exactly the
specified successful primitive replies. It retains the world and any
stack suffix. The [institution comorphism](../../../Silmaril/Calculi/Forth/Control/Institution/Thms.lean)
translates equations and refinements under profiles preserving the
structural words.

For equality of whole computations, [`compile_eq`](../../../Silmaril/Calculi/Forth/Control/Denotation/README.md)
uses the minimal handler over a lawful complete Elgot monad. Abort
and malformed operands use silent looping. `compile_tree` resolves
structural words and forwards source requests with an inert world.
It compares the resulting weak trees. The executable handler can
report faults instead.

| λRTL translation | What remains visible on finite success |
| --- | --- |
| [Register operations](../../../Silmaril/Calculi/Forth/Control/RTL/Thms.lean) | Numbered exit, atomic payload and **entire updated register file**. Reflection of graph satisfaction requires injective external label numbering. |
| [Positional normalization](../../../Silmaril/Calculi/Forth/Control/Normalized/Thms.lean) | Exit, structured payload and **primitive state**. Compilation must accept and the environment must agree with the initial file on named inputs. The final register file is projected away. |

For admitted typed entries, legal input records and a compatible stateful
powerset model, [`sat_le_context`](../../../Silmaril/Calculi/Forth/Control/Normalized/Institution/Thms.lean)
characterizes refinement by successes in every common Forth continuation.
[Transport from another monad](../../../Silmaril/Calculi/Forth/Control/Normalized/Effects/Thms.lean)
needs failure and a faithful iteration-preserving embedding into stateful powersets.

The inverse institution maps belong to [λRTL–λSSA normalization and adequacy](../../ssa/guides/rtl-ssa-adequacy.md).
They act on behavioral classes. Compare the [scoped named inverse](../../ssa/guides/rtl-ssa-version-equivalence.md)
with the [positional inverse on the admitted image](../../ssa/guides/rtl-ssa-positional.md).
Neither identifies arbitrary Forth programs with λSSA.

## Run effectful Forth in Forsp

```sh
lake build --wfail +Silmaril.Calculi.Forth.ForspBridge.Institution.Examples
lake env lean -DwarningAsError=true --stdin <<'LEAN'
module
import Silmaril.Calculi.Forth.ForspBridge.Institution.Examples
meta import Silmaril.Calculi.Forth.ForspBridge.Examples
open Silmaril.Calculi.Forth ForspBridge Examples

#eval probe count (start 3)
#eval probe refuse (start 3)

example : countdown.compiledArrow [.call "choose"] =
    countdown.compiledArrow [.prim (), .branch "choose" "stop"] :=
  inline_countdown
example (w : Nat) :
    Denotation.MayBlock (fun _ _ _ => False) (compiledTree loop (start w)) :=
  loop_blocked w
LEAN
```

One handler returns `[7, 9]` in world 0. The other faults with `[42]`
in world 4. The proofs inline one recursive call and show that a
request with no permitted reply can block.

The [compiler](../../../Silmaril/Calculi/Forth/ForspBridge/README.md)
is faithful on word syntax. Its institution span uses paired models
with matching flag tests and finite first-binding dictionaries.
Renamings of dictionary names must be injective. Hiding Forsp helper
requests and decoding represented exits gives equality of weak trees.
Independent finite executions agree in both directions for arbitrary
user reply relations. Raw traces and costs can differ.
[`projected_sat_iff`](../../../Silmaril/Calculi/Forth/ForspBridge/Views/Thms.lean)
reflects satisfaction at the selected view when the encoding of
observation labels is injective. For the smaller implementation using
reference Forsp closures, see [nine stack words](../logic/forth-forsp.md).
