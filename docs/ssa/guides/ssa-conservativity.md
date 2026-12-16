# Neel Krishnaswami’s λ_lab at refined types

Neel Krishnaswami developed both calculi, the rules and their soundness theory in
*ssa-v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [attribution and notices](../../../NOTICES/KrishnaswamiSSA),
[coverage ledger](../ssa-v2/concurrent.md) and
[corrections](../ssa-v2/corrections.md). The results below are new extensions.
The [pinned development](../../../Silmaril/SSA/Krishnaswami) is unchanged.

The questions are in `notes/lab-assertions.md` §6.1, (S8), (S9), (S12),
`notes/lab-assertions-issues.md` issue 2, and
`notes/concurrent/theorems.md` §6.1. We compare the real syntax
`SSA.LTm` with its image under `LTm.emb` in `SSA.Ref.CTm`
and under `Sequential.embed` in `SSA.Ref.RTm`.
The inner calculus has the thread-law flag set to false. Terms can still
contain thread operations. The [public declarations](../../../Silmaril/SSA/Conservativity/Thms.lean)
are in `SSA.Conservativity`.

## S8 · Lifting equations to refined types

**The endpoint-only claim fails for the pinned inner threaded rules.**
The obstruction already occurs with unrestricted assertions.
`Uniformity.incomparable` shows that on closed real regions, in one
fixed model, neither λ_lab equality nor inner equality contains the other.
There are positive lifting results for both calculi.

* `Annotated.leqv` and `Annotated.cder` interpret one calculation in both
  systems. Concrete λ_lab axioms and substitutions of equal values require
  partial typings at the leaves, with possibly different region effects.
  Transitivity uses the same intermediate term and refinement. Congruences
  carry the assertions at value binders, the type at a stoup binding, or
  the shared invariant in a loop. No premise supplies the target equation.
* `Conway.annotated` constructs the annotations automatically.
  `Conway.cder` lifts **every** λ_lab rule except `fix_unif` at unrestricted
  exits and input. The rule-set generator from `lean/SSA/Conc/MetaRules.lean`
  tracks the actual constructors of `LEqv`. Values can change in each
  congruence. The sole specification condition, `FreePre`, asks for an
  expressible ghost argument with a precondition admitting the empty state
  in every environment. A frame carries the rest. No condition is put on
  the postcondition or the region axioms. `type_reg` and `type_lab` derive
  intermediate typings using closed effect generators. Consequence permits
  any stronger input assertion on a region with these exits.
* `measured_uniformity` transports the second loop’s unfolding through an
  annotated commuting square. Stoup substitution is implemented by binding
  and two β steps. The first loop’s variant must be equivariant and
  well-founded, its existential closure must cover the trivial refinement,
  and the body must type with strictly smaller recursive calls. Then
  `CDer.fixUnique` identifies the solution. Purity of the comparison is
  unnecessary under these hypotheses.

The [ConcurrentSyntax guide](ssa-concurrent-syntax.md) describes
lifting with a closed invariant preserved by just the action symbols
in the endpoints. `LRule`, `LEqvOn`, `Conway` and `Structural` are
aliases of its `LabRule`, `LabOn`, `BasicEq` and `structural`.
Terms and proofs can pass directly between both APIs. The
reflection and successful-erasure results below reuse its proofs.

This extends the one-step `LAx.cder_reg` and `LAx.cder_lab` of
`lean/SSA/Conc/Embed.lean`. A failed intermediate typing rules out a
particular replay. Excluding every derivation requires a separate argument.
No inclusion or conversion rule was added.

### Why pure uniformity cannot be derived in general

The [witness](../../../Silmaril/SSA/Conservativity/Uniformity.lean) uses
one scheduler action per round and ignores the result. `Uniformity.one`
recurs at a single unit entry. `Uniformity.two` has a pair of unit
entries and always calls the first one. The second entry is dead.
There are no external exits. Krishnaswami’s `LEqv.fix_dead`
(`lean/SSA/Lab/Fix.lean`) uses pure uniformity with the first projection,
giving `Uniformity.equal_lab`. Both terms have the same partial typing,
including the same effect (`Uniformity.typed`).

`Uniformity.separate` excludes **every** derivation of the inner
equation for any effect algebra on this model. There are no region
axioms. `Uniformity.machine`, `valid`, `free` and `effects` check
equivariance, no invention, locality, (W1), (W2), the scheduler triple
and existence of an effect algebra. The underlying state and location
value are singletons. The name map is constant and thread and lock
identifiers remain genuine names. The construction does not require
injectivity of the location name map.

The [proof](../../../Silmaril/Proofs/SSA/Conservativity/TestRules.lean)
interprets arbitrary intermediate terms. Each return carries a bit
recording whether an action occurred. On a carrier with at most one
element a recursive call after an action yields a special marker.
Other carriers use ordinary least iteration by finite approximants.
The unfolding, parameter and diagonal laws all hold. The joint induction
over typing and equality tracks exit assertions, the total mode and
read-only effects. A variant permits well-founded uniqueness. A
read-only computation cannot produce the marker or set the bit.
Thus even read-only exchange, ghost laws and effect transfer preserve
the test. Thread operations can be interpreted opaquely because the
thread-law flag is false. The single-entry loop produces the marker
and the paired loop has no finite return.

This is a syntactic independence proof. The marker is **not** an
observable event of the source machine. The distinct
[machine uniformity theorem](../../../Silmaril/SSA/KrishnaswamiExtensions/Thread/TEqUnif/Thms.lean)
and the [revised rule](../../../Silmaril/SSA/KrishnaswamiRevised/Conc/Embed/Thms.lean)
have different conclusions. The counterexample does not address outer
thread laws, the standard heap instance, or restrictive exits in the
fragment without uniformity.

Two consequences sharpen the comparison. `Uniformity.independent`
rules out a derivation using all the other pinned λ_lab rules, by
`Conway.cder`. `Uniformity.sequential` proves the very same example
in the sequential calculus, using simulation.

`Uniformity.typed_at` gives both typings at **any** input assertion
`P`. By `Uniformity.equation_iff`, the inner equation is derivable
exactly when `P` entails false. The rule for impossible inputs gives
one direction. Inhabiting the input suffices to run the test in the
other direction.

`Uniformity.enabled` checks all premises of the proposed
`ConcurrentSyntax.Der.unif` rule. Product β and symmetry already prove
the commuting square in `CDer`. A single application of the extra rule
therefore yields the equation. `Uniformity.extension_iff` says that in
this extension the equation is derivable exactly when uniformity is
enabled or the input is impossible. The thread-law flag stays false.
This proves strictness of the extension and settles the admissibility
question in the ConcurrentSyntax guide. The argument needs no extra
weakening bound on the effect algebra.

### The sequential calculus includes uniformity

`Sequential.lift` applies to **full** `LEqv` including nested instances of
pure uniformity. It assumes `FreePre` and the sufficient effect laws in
`Sequential.Grades`. The unit effect provides all three predicates and
both the unit and the bound survive weakening. Branches can be joined
within each grade and a prefixed action remains within the bound.
`Sequential.coarse_grades` supplies an instance on every model.
`Sequential.ax_reg` and `Sequential.ax_lab` also lift single steps at
arbitrary common partial types, without those two assumptions.

The extra step uses Krishnaswami’s `Der.fixSim` from `lean/SSA/Ref/Sound.lean`.
Both loop bodies type for one round by narrowing the exit effects.
`Sequential.pure_lab` types the comparison map in total mode with all
predicates, including determinism. The induction hypothesis supplies
the equation for the commuting square. Neither loop needs a variant.
The sequential inclusion commutes with renaming and both substitutions.

A **common frame** also permits restrictive, dependent refinements.
`Sequential.framed_reg` and `Sequential.framed_lab` lift the full
unrefined theory. `Conway.framed_reg` and `Conway.framed_lab` lift the
threaded fragment above. At each environment, the input must entail
`⊤ ∗ F` and that assertion must imply the required precondition at
**every** exit. For a label the input condition is pointwise in its
argument. Effect predicates on the chosen exit refinements are arbitrary.
The frame, narrowing and consequence rules transport the equation.
The hypotheses are sufficient and do not require any endpoint or
intermediate derivation of the desired equation.
Lifting in the sequential calculus from endpoint typings alone at
arbitrary refinements remains open.

## S9 · Failure of conservativity

`Choice.nonconservative` answers the real-region question negatively for
the pinned rules. Compare two closed jumps, one carrying the result of a
pure instruction of type `1 → 1 + 1`, the other carrying the left injection.
The refined model interprets the instruction as left. Only `stoup`, `app`
and `rewrite` occur in the derivation. Both assertions are unrestricted.
There are no region axioms and the sole action, the scheduler, has a valid
`{emp} choice {emp}` specification. Neither program invokes it. The
effect algebra exists and the proof works for any such algebra.
`Choice.separate` uses the relational model with the instruction interpreted
as right. By `Interp.sound_lab` even the full λ_lab theory cannot equate
the two jumps. The difference comes from testing equality in **one** value
model. This example requires neither ghost code nor loop simulation.

`structural_reflects` gives a sufficient restriction on actual `CDerOn`
derivations. It excludes `rewrite`, `eqBot`, `eqEx`, `fixUnique` and `law`.
All typing rules and both thread flags are allowed. The proof interprets
extra nodes as a closed loop and commutes this interpretation through
renaming and both substitutions. Hence intermediate terms need not be real.
This auxiliary interpretation has no execution or erasure contract.
The separate annotated calculation supports syntactically justified value
rewrites. No minimality of the five exclusions is claimed.

`Sequential.nonconservative` uses the same two jumps and valid
specification. In `Der`, even application congruence asks for equality
in the fixed model. The proof only uses stoup typing, label reflexivity
and application congruence. It works for any sequential effect algebra
(`Sequential.choice_equal`) and instantiates one in the counterexample.

The witness specializes Krishnaswami’s `lean/SSA/Std/{Model,Specs,Thr,Eff}.lean`
and uses `lean/SSA/{Model/Rel,Lab/Sound}.lean`.

## S12 · Erasure and derivable deletion

`erase_subst` and `erase_ren` transport **successful** erasure.
`Deletes` specifies local elimination of a functional observation with
an available witness, an unused fresh name, a matched inhale/exhale or a
fresh-name-prefixed matched pair. The last two require availability
(`Avail` or `AvailNu`) and determinate exhale. Observation needs a
weakened erased body, so its witness may still occur in ghost code.
`Removes` checks the two partial typings at each local step. Steps compose
and lift through the pin’s typed one-hole contexts when laws are closed
under substitution. `Removes.erasure` and `erasure_in_label` prove both
the computed erasure and a refined equation when the result is real.

`probe_iff` gives a necessary **and** sufficient condition for a matched
pair followed by an immediate return, with determinate exhale at unrestricted
input and exits in the standard inner calculus. The condition is availability
on every heap. `avail_of_teq` proves necessity even for an arbitrary body
after the first inhale. Agreement must match the immediate exit in the
inert environment, so the first step needs a compatible resource.
`probe_erase`, `probe_typed`, `done_typed`, `bot_determinate` and
`blocked_not_equal` exhibit the failure at the false assertion. Both
programs type and erasure succeeds, yet no inner equation relates them.

See `lean/SSA/Conc/{Rules,EqLaw,CtxTy,Embed}.lean` and
`lean/SSA/Std/EqTEqEff.lean`. The matched pair adds a resource and then
removes it. The reverse order can change the heap. The concurrent
`CLaw` has neither a general reverse cancellation nor a replacement
rule. The threaded deletion criterion is sufficient in general, and exact only
for the stated probe. The pin’s partial erasure rejects thread nodes and
computational uses of a removed binder. It does not implement the later
variable separation proposed in `notes/lab-assertions-fork.md` §9.

### Sequential deletion and the reverse order

`Sequential.erase` removes the four ghost forms by the same strengthening
test as `CTm.erase` and rejects `par`. It retracts `Sequential.embed`
and successful erasure respects renaming and value substitution.
`Sequential.Eliminates.sound` proves both erasure and equality in `Der`
for recursive deletion in regions and labels. It propagates the
refinements under all real formers. The leaf conditions of
`Sequential.Delete` include the four deletions above and two more.

* For `RTm.havoc Q`, exhale **then** inhale, `Der.exhaleInhale`
  requires strict exactness. Each environment admits at most one resource.
  The precondition is `Q ∗ F`.
* `Der.replace` identifies specification code with an implementation.
  Deletion further requires an unused result, a total, nonblocking
  **read-only** implementation and a typed stoup binding for it.
  The input is strictly exact, the output satisfies `NoChoice` and
  the model’s name map is surjective. Framing the implementation and
  applying `Der.discard` completes the proof. Both local endpoints
  are partially typed. Replacement by an arbitrary state-changing
  implementation would not justify deletion.

`Sequential.havoc_iff` characterizes exhale/inhale before an immediate
return at `Q ∗ emp`. It assumes determinate exhale, both partial typings
and the machine, separation algebra, specification and axiom hypotheses
of `Der.sound`. Strict exactness is **necessary and sufficient**.
`Sequential.exact_of_agree` proves necessity. With no other frame,
exhaling any member of `Q` leaves the empty state. The subsequent
inhale therefore has the same outcomes for any two initial members.
Returning immediately distinguishes them because the returned states
have no private names. Hence they must have been equal.

`Sequential.std_havoc_iff` discharges the soundness and typing hypotheses
on the standard heap with the coarse effect algebra and trivial exit.
`Sequential.cell_determinate` and `Sequential.cell_not_equal` exhibit
an unspecified cell. Its initial contents can be 0 or 1. The two sides
type and erasure succeeds (`Sequential.havoc_typed`, `done_typed`,
`havoc_erase`), but the equation is underivable. Determinacy of the
resource removed from a given heap is weaker than uniqueness of the
resource put back. See `lean/SSA/Ref/{Sound,GhostLaws,Replace}.lean`,
`lean/SSA/Nom/Restriction.lean` and `lean/SSA/Std/HeapAlongSteps.lean`.

The two exact criteria concern immediate returns. A general continuation
can hide changes or not return at all. No decision procedure for general
erasability is claimed. The scope is the pinned calculi and the real
λ_lab embedding, without translating ghost syntax to additional opaque
λ_lab instructions.

## Check

```sh
lake build --wfail +Silmaril.SSA.Conservativity.Thms
make check CHECK_TARGETS='+Silmaril.SSA.Conservativity.Thms'
lake env leanchecker --fresh Silmaril.SSA.Conservativity.Thms
```
