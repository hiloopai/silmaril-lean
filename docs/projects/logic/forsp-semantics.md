# Compositional Forsp semantics and normalization

[Forsp project](../forsp/README.md) · [Forsp and Forth quickstart](forsp-forth.md)

Two programs can agree on the value they return while making different
requests or leaving different stores. Follow one of two routes.

- [Expose a request](#follow-a-primitive-request), [interpret it in a monad](#commands-and-values-in-an-effect-monad)
  and [compose typed or untyped programs](#which-equations-compose).
- [Normalize λRTL to λSSA](#normalize-λrtl-to-λssa) and
  [compile to Forsp](#compile-to-forsp). [Run a compiled loop](#run-a-normalized-graph)
  to see which parts of the store reach the caller.

## Follow a primitive request

| Interface | What crosses the interface |
| --- | --- |
| [Machine](../../../Silmaril/Calculi/Forsp/README.md#open-transitions) | `Dispatch A` is an inductive type indexed by one `Carriers` record for symbols, data, primitives, environments, stacks and worlds. Operations and laws are separate. [`step_transition_iff` and `step_request_iff`](../../../Silmaril/Calculi/Forsp/Thms.lean) distinguish a local transition from a request. `resume` consumes one reply with the remaining code and saved frames. |
| [Implementations](../../../Silmaril/Calculi/ForspImplementations/README.md) | Lawful storage plus agreement with a portable total handler gives a [fully faithful functor](../../../Silmaril/Calculi/ForspImplementations/Thms.lean) to relational models. `storageIso` replaces storage by lists up to observable behavior. Model maps respect quote and allocation, are injective on symbols, preserve replies and lift every target reply. Bounded outcome sets map by direct image. |
| [Interaction trees](../../../Silmaril/Calculi/ForspITree/README.md) | `denote` unfolds the machine without fuel or a handler. Each visible event contains a primitive and a store. Its continuation accepts an action and a new store. Weak trees hide finite silent steps. |
| [Bounded self-interpreter](../../../Silmaril/Calculi/ForspMeta/Thms.lean) | `walk_tick` exposes exactly the same dispatch and reply continuation in the fixed Forsp code. [`guest_returns_iff`](../../../Silmaril/Calculi/ForspITree/Examples.lean) recovers all finite guest returns by varying the budget in the quoted input. |

The [unbounded self-interpreter](../../../Silmaril/Calculi/ForspMetaTree/README.md)
reuses that tick. Its guest has no fuel argument. After forwarding requests,
hiding administrative steps and decoding returns,
[`internal_eq`](../../../Silmaril/Calculi/ForspMetaTree/Thms.lean) gives
**equality of open weak trees**. Its [program functor](../../../Silmaril/Calculi/ForspMetaTree/Kleisli.lean)
agrees with direct execution before and after folding a handler. [Nested Lisp](../../../Silmaril/Calculi/ForspMetaTree/Composition.lean)
still has its Lisp budget. Raw host divergence is compared for total
deterministic handlers. The standalone text demo is a separate program.

For **any** primitive reply relation, [`returns_iff`, `mayBlock_iff` and
`mayDiverge_iff`](../../../Silmaril/Calculi/ForspITree/Thms.lean) match
tree observations with operational runs in both directions. A fault
returns its store. Blocking means reaching an unanswered request.
Divergence requires one infinite path. All three can coexist with success.

Run the shell blocks from the repository root using the [pinned toolchain](../../../lean-toolchain).

```sh
lake build --wfail +Silmaril.Calculi.ForspITree.Examples \
  +Silmaril.Calculi.ForspMetaTree.Thms +Silmaril.Calculi.ForspMetaTree.Examples
lake env lean -DwarningAsError=true --stdin <<'LEAN'
module
import Silmaril.Calculi.ForspITree.Examples
import Silmaril.Calculi.ForspMetaTree.Thms
meta import Silmaril.Calculi.ForspMetaTree.Examples
open Silmaril.Calculi ForspMeta.Choice

def pending {A : Forsp.Carriers} : Forsp.Dispatch A → Option A.P
  | .transition _ => none
  | .request p _ => some p

#eval pending (Forsp.dispatch lang program)
#eval match Forsp.dispatch lang program with
  | .transition (.more c) => pending (Forsp.dispatch lang c)
  | _ => none

open ForspITree
example : ForspMetaTree.internal lang program = denote lang program :=
  ForspMetaTree.internal_eq lang program
example : Blocked (spec false) (denote lang program) := Examples.ask_blocked
example : Returns (spec true) (denote lang program) (.ok { program.store with world := 1 }) :=
  (Examples.ask_returns true _).mpr ⟨rfl, .inl rfl⟩

#eval (ForspMetaTree.Demo.choices 400 true).map fun
  | some (.done st) => ("done", st.world)
  | some (.error _ st) => ("fault", st.world)
  | _ => ("unfinished", 0)
#eval (ForspMetaTree.Demo.choices 400 false).length
#guard [true, false].all fun enabled =>
  ForspMetaTree.Demo.choices 400 enabled ==
    (ForspMeta.interpretAll lang (replies enabled) 3 program).map some
LEAN
```

Resolving `ask` gives `none`. Forcing it gives `some PUnit.unit`.
The proofs use the **same** tree for both primitive specifications.
With 400 host steps the interpreter reports `[("done", 1), ("fault", 2)]`
or zero paths when replies are disabled. The guard compares the **entire**
decoded results with a three-step bounded guest run for each setting.

## Compose programs

The [untyped category](forsp-category.md) has one object. Its arrows are
instruction lists with no pending top-level quote. A trailing quote could
consume the first word of the suffix.
[`Program.seq`](../../../Silmaril/Calculi/ForspCategory/Defs.lean) appends
code. Success threads the entire environment, stack and world into the
suffix. A fault skips the suffix and retains the store.

### Commands and values in an effect monad

For list storage, the [Elgot interpretation](../../../Silmaril/Calculi/ForspElgot/README.md)
factors through the open tree. The two routes give equal functors.

```text
programs ── openTree.semantics ──▶ Kleisli category of weak trees
   │                                               │
   │ I.semantics                                   │ fold requests
   └──────────────▶ Kleisli category of m ◀─────────┘
```

[`fold_semantics`](../../../Silmaril/Calculi/ForspElgot/Kleisli/Thms.lean)
uses a lawful monad `m` with lawful complete Elgot iteration. A change
of effects must preserve `pure`, bind and the chosen iteration.
[`tree_append`](../../../Silmaril/Calculi/ForspElgot/ITree/Thms.lean)
gives equality of weak trees before interpreting any request.

For carriers `A`, the [result monad](../../../Silmaril/Calculi/ForspElgot/Defs.lean)
is `Computation A m = ExceptT (Fault A.S) (StateT A.Store m)`.
A command returns `Unit`. An expression returns `A.Value` by popping the
top item, or faults on an empty stack. Existing faults retain their store.
[`denoteValue_append`](../../../Silmaril/Calculi/ForspElgot/Thms.lean)
runs the prefix as a command and extracts a value only at the end.

```sh
lake build --wfail +Silmaril.Calculi.ForspElgot.Examples.Thms +Silmaril.Calculi.ForspCategory.Defs
lake env lean -DwarningAsError=true --stdin <<'LEAN'
module
import Silmaril.Calculi.ForspElgot.Examples.Thms
import Silmaril.Calculi.ForspCategory.Defs
open Silmaril.Calculi ForspElgot ForspElgot.Examples ForspCategory
open scoped Silmaril.Elgot.Nondet

def ask : Program "quote" Nat Unit := Program.word (.sym "ask") (by simp)
def query := ask.seq (Program.quote (.data 42))
def value : Computation A SetM A.Value := (guest true).expression query.body

example (s : List A.Value) :
    (.ok (.data 42), { initial s with world := 1 }) ∈ₘ value.run.run (initial s) :=
  (askThenQuote_iff true s _).mpr ⟨rfl, .inl rfl⟩
LEAN
```

The proof is silent. One possible result is 42 with the original stack and
world 1. The [other reply](../../../Silmaril/Calculi/ForspElgot/Examples/Thms.lean)
faults in world 2. For `SetM`, [membership](../../../Silmaril/Calculi/ForspElgot/Relational/Thms.lean)
is equivalent to a finite terminal run followed by the specified observation.
For a total deterministic handler, an empty outcome set means divergence.
For another monad, `observed_denoteConfig` needs an iteration-preserving
map to `SetM` that agrees on primitive replies.

**Changing implementations** keeps `m` fixed. For [list and array storage](../../../Silmaril/Calculi/ForspImplementations/Elgot/README.md),
a [commuting step and outcome map](../../../Silmaril/Calculi/ForspImplementations/Elgot/Thms.lean)
transports iteration. Lawful storage and matching handler effects suffice
for projection. Configuration and value semantics are
[natural transformations](../../../Silmaril/Calculi/ForspImplementations/Elgot/Kleisli.lean)
on lawful implementations. For [relational models](../../../Silmaril/Calculi/ForspImplementations/Elgot/Relational.lean)
this gives direct image, including faults and residual stores. The theorem
does not identify raw trees with different event types.

### Which equations compose?

- For a **fixed machine**, [relational semantics](../../../Silmaril/Calculi/ForspCategory/Category/Thms.lean)
  is a functor to relations on live and exceptional stores. It is faithful
  on the quotient by equality of finite outcomes. This quotient forgets
  requests, cost and infinite paths.
- The [institution](../../../Silmaril/Calculi/ForspCategory/Institution/Thms.lean)
  compares observed behaviors by equality or inclusion. Signature changes
  rename programs and act on models by precomposition. Equations valid in
  [every model](../../../Silmaril/Calculi/ForspCategory/Validity/Thms.lean)
  compose. Equality in just one lossy view can fail after appending code.
- [Open satisfaction](../../../Silmaril/Calculi/ForspCategory/TreeInstitution/Thms.lean)
  means weak-tree equality or trace inclusion. Both imply
  [observed satisfaction](../../../Silmaril/Calculi/ForspCategory/Observation/Thms.lean).
  Finite returns can miss a request followed by silent divergence. Open
  equality is equivalent to agreement of the arrows for every handler in
  every lawful complete Elgot monad on the same list carriers. The converse
  tests the open handler itself in a universe containing the trees (`Type → Type 1`).
- In the [typed category](forsp-typed-category.md), objects specify lexical
  history and stack shape. Arrows retain emitted code and a total function.
  [`forgetCode`](../../../Silmaril/Calculi/ForspTypedCategory/Thms.lean)
  gives the quotient by equality of functions. `kleisli m` embeds these
  functions with `pure` in a lawful monad, faithfully if `pure` is injective.

```sh
lake build --wfail +Silmaril.Calculi.ForspTypedCategory.Examples.Thms
lake env lean -DwarningAsError=true --stdin <<'LEAN'
module
import Silmaril.Calculi.ForspTypedCategory.Examples.Thms
meta import Silmaril.Calculi.ForspTypedCategory.Examples.Defs
open CategoryTheory Silmaril.Calculi ForspTypedCategory Examples
def answer := direct 21 ≫ double
example : (semantics.map answer ((), ())).2 = (42, ()) := rfl
#eval match Forsp.Reference.run 12 answer.erase with
  | .done st => some st.stack
  | _ => none
LEAN
```

The composite pushes 21 and doubles it. The proof computes its semantic
stack. Running its erased code gives `some [.data 42]`.
[Allocating and projecting a pair](../../../Silmaril/Calculi/ForspTypedCategory/Examples/Thms.lean)
can leave the same number but advance the fresh-label counter. Full-store
execution therefore cannot factor through `forgetCode`.

[Erasure](../../../Silmaril/Calculi/ForspTypedCategory/Erasure/Thms.lean)
maps typed arrows to balanced code. A [realization](../../../Silmaril/Calculi/ForspTypedCategory/Realization/Thms.lean)
pairs a semantic input with a logically related store. Both projections
commute with execution. On these inputs, reference replies give a
[unique successful store](../../../Silmaril/Calculi/ForspTypedCategory/Interaction/Thms.lean).
For ground outputs, [stack equations and refinements](../../../Silmaril/Calculi/ForspTypedCategory/Observation/Thms.lean)
both reduce to stack equality on representable inputs.
[`fold_trees`](../../../Silmaril/Calculi/ForspTypedCategory/Effects/Thms.lean)
holds for arbitrary lawful Elgot handlers. The [checked file comparison](../../../Silmaril/Calculi/ForspTypedCategory/File/Thms.lean)
uses reference replies and needs injective `pure` for the Elgot converse.

## Normalize λRTL to λSSA

Under the assumptions below, each compiler guide instantiates this diagram with
**isomorphisms of institutions**. The two routes from top left to bottom
right agree. The arrows preserve and reflect satisfaction of comparisons
between programs. The inverses act on observational classes or realizable
meanings. They do not reconstruct the original syntax.

```text
λRTL execution    ─── normalization ───▶ λSSA execution
      │                                        │
   adequacy                                 adequacy
      │                                        │
      ▼                                        ▼
λRTL denotation   ─── normalization ───▶ λSSA denotation
```

| Compiler guide | Domain of the isomorphisms |
| --- | --- |
| [Named regions](../../ssa/guides/rtl-ssa-version-equivalence.md) | [Acyclic](../../../Silmaril/SSA/LambdaRTL/Version/Equivalence/Thms.lean) and [structured recursive](../../../Silmaril/SSA/LambdaRTL/Version/Equivalence/Structured/Institution/Thms.lean) regions use dominance-scoped SSA over version-zero inputs. For arbitrary acyclic contexts, [`quotientIso`](../../../Silmaril/SSA/LambdaRTL/Version/Equivalence/Judgements/Thms.lean) instead identifies judgements satisfied by the same models. |
| [Named cyclic graphs](../../ssa/guides/rtl-ssa-adequacy.md) | First-match lookup searches the whole table. Lexical blocks receive one packet. [`blockSquare`](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Adequacy/Institution/Thms.lean) relates transfer machines to simultaneous block equations. [`Paths.square`](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Adequacy/Finite/Institution/Thms.lean) relates finite primitive paths to least solutions. [Both squares](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Adequacy/Institution/Comorphisms/Thms.lean) also hold for institution comorphisms. |
| [Positional Isotope λSSA](../../ssa/guides/rtl-ssa-positional.md) | [`denotationIso`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Normalization/Institution/Thms.lean) factors through the named compiler. Its target is the [observational image](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Normalization/Institution/Transfer/Thms.lean) of admitted sources. Operational squares use stateful or writer powersets. No infinite name supply is needed. |

**Named programs.** Fix decidable register and label equality and a lawful
monad. Packet decoding must satisfy `unpair (pair a b) = pure (a, b)`.
Recursion uses lawful complete Elgot iteration. Fresh registers for the
inverse require `Infinite V`. Forward versioning needs no such assumption.
Classes compare all models and common inputs. Across languages the observable
is `m (Label × Payload)`. The [RTL adequacy theorem](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Adequacy/Thms.lean)
itself keeps the register file. To recover chosen registers at the exit,
apply `LiveOut.attach` before normalization.

**Positional programs.** Keep decidable register and label equality.
Fix distinct input names, ordered exits, typed primitive signatures and
a lawful complete Elgot monad with absorbing failure. Raw and typed primitives agree on encoded inputs. Instructions
with bottom effect are pure. [Admission](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Normalization/Thms.lean)
requires elaboration and typing. Inputs agree on captured slots. Observe the
first matching exit position, payload and monadic effects. The
[operational comparison](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Normalization/Operational/Thms.lean)
uses `StateT σ SetM` and retains the final external state.

**Finite paths.** Elgot laws alone do not characterize finite reachability.
The named [least-solution theorem](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Adequacy/Finite/Thms.lean)
uses a faithful, iteration-compatible trace view, including `Part`, powersets
and ordered logs. These are possible finite returns. An empty set cannot
distinguish blocking from divergence.

For two admitted sources, [`arrow_eq_iff_paths`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/TraceAdequacy/Institution/Thms.lean)
characterizes equality of positional arrows by equality of source observations
at **every typed input and initial external state** in a compatible model
with a faithful trace view. [Writer powersets](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/TraceAdequacy/Thms.lean)
retain ordered logs on successful paths, without a cancellation law.

```sh
lake build --wfail +Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Examples.Thms
lake env lean -DwarningAsError=true --stdin <<'LEAN'
module
import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Examples.Thms
meta import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Examples.Defs
open Silmaril.SSA.LambdaRTL.CFG.Cyclic Adequacy Examples
#eval test 3 4
#eval test 3 5
example (n : Nat) :
    denoteSSA partialCounter.val (Comparison.version counted).graph (fun x => input n x.1) =
      Part.some (1, n + 1) := normalized_value n
LEAN
```

Budget 4 gives `none`. Budget 5 gives `some ((1, 4), 0)` for the exit,
accumulator and final countdown. The theorem identifies the normalized
exit and payload for every initial countdown.

## Compile to Forsp

The [control compiler](../compilers/forsp-control.md) has a forward
simulation under `Supports`. For Isotope λSSA, the
[converse](../../../Silmaril/Calculi/ForspControlCategory/Thms.lean)
uses `Exact`. Every prescribed reply must be available and any extra
reply must be a fault. This yields an iff for **finite successes**, even
with stateful nondeterminism. It also covers [successful tree returns](../../../Silmaril/Calculi/ForspControlCategory/ITree/Thms.lean)
and [value extraction](../../../Silmaril/Calculi/ForspControlCategory/Elgot/Thms.lean).
It does not equate whole trees or classify unsuccessful paths.

The [λSSA compiler](../../../Silmaril/Calculi/ForspControlCategory/README.md) induces two maps.

- The [faithful functor](../../../Silmaril/Calculi/ForspControlCategory/Category/Thms.lean)
  acts on relations definable in one model between ports `Fin n × Value α × W`.
  [`Bounded` and `Realizes`](../../../Silmaril/Calculi/ForspControlCategory/Ports/Defs.lean)
  require successful exits in range and every successful store to have
  a restored library, one boxed exit above the untouched suffix and the
  final world. The relation is uniform over suffixes. Thus [SSA linking](../../../Silmaril/Calculi/ForspControlCategory/Ports/Thms.lean)
  agrees with Forsp concatenation. No fullness claim is made.
- The [institution comorphism](../../../Silmaril/Calculi/ForspControlCategory/Institution/Thms.lean)
  translates equations and refinements to exact profiles of the shared
  Forsp institution. `valid_iff` uses a canonical profile for every native
  model. This gives no isomorphism with unrestricted Forsp.

```sh
lake build --wfail +Silmaril.Calculi.ForspControlCategory.Examples.Thms
lake env lean -DwarningAsError=true --stdin <<'LEAN'
module
meta import Silmaril.Calculi.ForspControlCategory.Examples.Defs
open Silmaril.Calculi.ForspControlCategory Examples
#eval execute (compile (link split finish)) 8
#eval execute ((compile split).seq (compile finish)) 8
LEAN
```

Both routes select exit 0 with payload `((7, 42), 11)` and final world 12.
[The pipeline theorem](../../../Silmaril/Calculi/ForspControlCategory/Examples/Thms.lean)
compares arrows for every exact model.

For the **direct mutable λRTL compiler**, [`run_named` and `run_graph`](../../../Silmaril/Calculi/ForspControlCategory/RTL/Thms.lean)
retain the entire register file as the Forsp world. For an `Option` value
algebra they reflect finite successes of joins and cyclic graphs.
Reflecting graph comparisons requires injective external label numbering.
The [structured loop simulation](../../../Silmaril/Calculi/ForspControl/RTL/Thms.lean)
is forward only. `NoClobber` applies to the unversioned lexical comparison.

### Run a normalized graph

The [composed compiler](../../../Silmaril/Calculi/ForspControlCategory/Normalized/README.md)
versions a cyclic λRTL graph, elaborates the positional λSSA table and
emits balanced Forsp. [`compile?`](../../../Silmaril/Calculi/ForspControlCategory/Normalized/Defs.lean)
returns `none` if elaboration fails, even in an unreachable block.

The input record pairs unit with the initial bit (`inl unit`). Start
both runs in world 0 with a quote symbol below the record as a marker.
Vary only the number of back edges the primitive requests.

```sh
lake build --wfail +Silmaril.Calculi.ForspControlCategory.Normalized.Examples.Thms
lake env lean -DwarningAsError=true --stdin <<'LEAN'
module
import Silmaril.Calculi.ForspControlCategory.Normalized.Examples.Thms
meta import Silmaril.Calculi.ForspControlCategory.Normalized.Examples.Defs
open Silmaril.Calculi ForspControl ForspControlCategory.Normalized Examples
open Silmaril.Isotope.Bridge.NamedFlat.Normalization.Examples (poll port admitted)

def pollCode := compile? (A := Unit) counter.opcode poll port.exits port.names port.context
example : pollCode = some polling := accepted counter.opcode admitted

def trial (back : Nat) : Option (Silmaril.Isotope.Value Unit × Nat) := do
  let p ← pollCode
  let reply : Op Unit Unit Nat := fun _ _ s =>
    some (if s < back then .inr (.inr .unit) else .inl .unit, s + 1)
  let start := p.start ⟨library, [box (.pair .unit (.inl .unit)), .sym .quote], 0⟩
  match Forsp.run rules (handler (fun _ => .unit) reply) 2000 start with
  | .done ⟨_, [.data (.val x), .sym .quote], s⟩ => some (x, s)
  | _ => none

#eval trial 0
#eval trial 1
LEAN
```

Both return through exit 0 (outer `inl`) above the untouched marker.
Stopping immediately gives `some (inl (inl unit), 1)`. One back edge
overwrites the bit and gives `some (inl (inr unit), 2)`.
The proof ties the executable compiler to the typed translation.

- [Runs and continuations](../../../Silmaril/Calculi/ForspControlCategory/Normalized/Thms.lean)
  need successful elaboration, capture slots agreeing with the source
  registers, bijections to small atom, state and opcode types, and
  `Exact` for the transported replies. No typing premise is needed.
  `runs_iff` and `itree_iff` match finite successes on first matching
  exit position, payload and final primitive state. Final registers
  are hidden unless explicitly returned. `seq_iff` passes the tagged
  result to any balanced continuation. To call another normalized entry,
  build its capture record first.
- [Satisfaction](../../../Silmaril/Calculi/ForspControlCategory/Normalized/Institution/Thms.lean)
  uses admitted sources and the positional model assumptions above.
  On legal records and initial states, `sat_eq` and `sat_le` preserve
  and reflect equations and inclusion. `sat_arrow` compares typed arrows
  in one model. `class_eq_iff` tests source classes in all canonical
  profiles. Opcode renaming respects translation when the opcode maps
  commute. There is no inverse here on arbitrary Forsp code.
- [Effects](../../../Silmaril/Calculi/ForspControlCategory/Normalized/Effects/Thms.lean)
  retain ordered logs. `sat_embedded` reflects equality in an Elgot
  model with absorbing failure via a faithful map to stateful powersets
  preserving `pure`, bind and iteration. In the [poll proofs](../../../Silmaril/Calculi/ForspControlCategory/Normalized/Examples/Thms.lean),
  the poll and a silent loop have equal success sets when the primitive
  is blocked. The counter model separates them. A successful log has zero or more
  back edges followed by exactly one stop.
