# Can one forgotten atom change an infinitely marked SC run?

**Any failure of unrestricted feedback uniformity on the standard heap
would distinguish two inputs of the same source loop that differ by one
private swap.** Every projected finite batch would agree on all five
observations. Yet **one fixed named observer** would distinguish every
pair of *unprojected* batch lengths. Comparing just one such pair per
swap suffices for the feedback equation, even with live children.

**Neel Krishnaswami**, [*ssa-v2*][credit], `notes/concurrent/refinement.md`
§4.15, row 5 and the plan at `153324c3c2e422a8ec4db99276edf78bd1c7926d`.
The question remains open at `e04d168ec2635047a28e811ac3a9ae083c458cab`.
Krishnaswami proves [uniformity with name retention][row], states the
[unrestricted law on runs][law] and uses it in [standard soundness][sound].
Here are independent proofs building on his pool, resumption and
renaming results. **Unrestricted `Unif` is still open.**

For [question (O) and the no-fork rule](same-image.md), the divergence
proof extends to a thread in a known, sound pool. The marked proof
also covers children joined across multiple rounds.

## Which square?

For bodies `c, c'`, a map `τ` of feedback states and a common exit
type, [`Square`][defs] takes exactly the premises of `EqSemRuns.Unif`
for the given data. The parameters support both bodies, the map, both
invariants and the exit post. Transport along `τ` is required only at
parts admitting a fitting start. The bodies are partially valid on
runs. At **each** supported invariant entry `(x, p)` and sufficient
reservation, running `c x` then projecting the backedge by `τ` is
equal on runs to `c' (τ x)`. This quantifies over all fitting named
observers. The desired equation compares the two loops at that entry
with the original exit post. No syntactic derivation is required.

## Proof index

| Header and declarations | What they prove |
| --- | --- |
| [`SSA.Pool.RunLimit.limit_div`, `stationary`, `divAt`][tree] | A one-way square with `UnifHypR` preserves autonomous divergence at any named endpoint. Requires finite sets of nominal base outcomes. No threadwise validity, name retention or observer branching bound. |
| [`SSA.Pool.UniformSwap.Contact.infs_of_swapInvariant`][swap] | For a one-way `RunSquare`, source-loop equivalence under each private transposition suffices for marked inclusion. No finite branching assumption. |
| [`SSA.Designated.Ref.RunLimit.alternative`][model] | At each entry, either the full equation holds or a forward `MarkTest` separates the loops there. In the latter case both `SourceTest` and [`Recurs`][contact] hold. |
| [`MarkTest.batches`, `BatchTest.not_le`, `not_sourceTest_of_batches`][model] | Extract one observer for all batch lengths. A one-way comparison at some lengths for each private swap excludes `SourceTest`. Literal equality suffices by `BatchTest.ne`. |
| [`typed_square`, `label_failure`][label] | Purity, four partial label typings on runs and the semantic square suffice to extract both obstructions from failure with an arbitrary common exit. |
| [`SSA.Designated.SC.Std.unif_obstruction`, `fixUnif_runs_of_tests`][std] | The first takes the negation of Krishnaswami’s actual `(poolEqRuns 𝔸).Unif`. The second proves the label equation if either obstruction is excluded at each parameter and obligation. Includes binary choice. |

The model results use W1, machine equivariance, no invention, local
base actions and [finite nominal outcomes][finite]. The standard
machine discharges them. The [earlier contact criterion][contact]
required threadwise typings for the full equation. Here even the
autonomous divergence argument uses only validity on runs.

## What the test sees

For the same square, a [`SwapWitness`][defs] gives inputs `x` and
`y = (i j) • x` at a common part and reservation. Atom `i` occurs
in `x`. Atom `j` is fresh for `x`. Neither occurs in the fixed
parameters, the image or the part. **Both are reserved** and the
observer can use them. Both entries satisfy the invariant and
`τ y = τ x`.

* `projected` compares the two batches of each length after applying
  `id + τ`. The [two comparisons][extract] go through the same target batch.
* `marked` distinguishes the two source loops, with the observer
  unchanged. Renaming the whole test would change the question.
* `unprojected` fixes a single observer, table, token, reservation and
  start **before** quantifying over lengths. For all `n, m` it can
  obtain infinitely many marks with `rounds c n x` and cannot with
  `rounds c m y`. It [resumes][batch] the original source continuation
  on receipt of an unprojected result. Its own resumption steps
  cannot count as marks. Finite batch length does not bound run time.

The original separation, the private swap and recurring contact may
use different starts. A mere exposure of a private name gives no such
distinguishing test. The unresolved step is to preclude the test from
the projected square alone, or construct a square exhibiting it.
The resumption observer receives the unprojected backedge. After
projection it may lack an atom needed to resume. Agreement of
projected batches gives no immediate comparison at this observer.

## Two different infinite arguments

For autonomous divergence, [freeze the observer][fixed] and use
arbitrarily late bottom cutoffs. [Normalize pending backedges][frontier]
in the finite pool. [Finitely many successors up to renaming][succ]
let one actual successor retain arbitrarily late cutoffs. [Coinduction][compact]
gives a bottom thread or continuing internal steps. [Replaying the
prefix][arrival] and switching at the [first changed handoff][suffix]
preserves the particular observer endpoint. Termination, coverage,
joint stuckness and the reverse inclusion use [Krishnaswami’s finite
and reverse comparisons][four].

For infinitely many marks, [freshen one private atom at a time][fresh].
If the source tests cannot distinguish the change, [merge the pool,
replace just the parent and split again][replace]. The other threads
keep their names and resources. [Reserve the probes before the prefix][advance]
so the projected observer can legally resume. Each stage gives an
entire target run or advances past a real target mark with an
infinitely marked source suffix. This constructs one infinitely
marked run without any inference from arbitrarily many finite marks.

## Run the client

The map forgets an atom even in the empty heap. Different first-round
results coalesce after two rounds. The last theorem takes a valid
semantic square as input and proves feedback equality. It places no
separate restriction on the threads in the common second round.

```sh
d=$(mktemp -d)
doc=docs/ssa/ssa-v2/comparisons/run-limit.md
awk '/^```lean$/ {p=1; next} /^```$/ {p=0} p' "$doc" > "$d/Client.lean"
make check CHECK_TARGETS="+Silmaril.SSA.LocalDivergence.Runs.Thms"
lake env lean -R "$d" -DautoImplicit=false -DwarningAsError=true -o "$d/Client.olean" "$d/Client.lean"
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" leanchecker --fresh Client' sh "$d"
```

```lean
module
import Silmaril.SSA.LocalDivergence.Runs.Thms

namespace SSA.Designated.SC.Std

open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.RunLimit
open _root_.SSA.Std (equivariantD16 noInventD16 localActD16)
open Nom Pool SepAlg
open scoped ProdAlg Pointwise

-- The first backedge retains its atom. The second round is an
-- arbitrary common tree, which may itself spawn threads or loop.
abbrev Input := ℕ ⊕ ℕ
abbrev StepTree := (thr ℕ).Tr (Unit ⊕ Input)

def phase : Input → Unit ⊕ Unit
  | .inl _ => .inl ()
  | .inr _ => .inr ()

noncomputable def body (w : StepTree) : Input → StepTree
  | .inl i => Tree.ret (.inr (.inr i))
  | .inr _ => w

abbrev Owned := Part ℕ (Heap ℕ) (thr ℕ).Fml

theorem forgets_atom : ¬ KeepsNames ∅ (Set.univ : Set (Input × Owned)) phase := by
  intro keeps
  let p : Owned := (Heap.empty, FMap.empty, FMap.empty, FMap.empty)
  let F := ∅ ∪ supp (𝔸 := ℕ) (phase (.inl 0)) ∪ supp p
  obtain ⟨i, fresh⟩ := Infinite.exists_notMem_finset F
  have h : supp (Sum.inl i : Input) ⊆ F := keeps (.inl i) p trivial
  have atom : supp (𝔸 := ℕ) i ⊆ F := supp_subset fun π fix =>
    Sum.inl.inj ((supports_iff_supp.mpr h) π fix)
  rw [supp_name] at atom
  exact fresh (atom (Finset.mem_singleton_self _))

theorem after_two (w : StepTree) (i j : ℕ) :
    Tree.rounds (body w) 2 (.inl i) = Tree.rounds (body w) 2 (.inl j) := by
  simp only [Tree.rounds, body, Tree.ret_bind, Sum.elim_inr]

theorem different_first (w : StepTree) : body w (.inl 0) ≠ body w (.inl 1) := by
  intro eq
  have h := Sum.inr.inj (Sum.inr.inj (Tree.ret_inj eq))
  exact Nat.zero_ne_one h

-- Discharge the guard without any condition on descendants.
theorem no_swap_test (w : StepTree) (sc : Finset ℕ)
    (J : Set (Input × Owned)) :
    ¬ SourceTest (thr ℕ) J sc (body w) phase := by
  rintro ⟨_, x, _, i, j, test⟩
  apply test.unprojected.ne 2 2
  cases x with
  | inl a => rw [Sum.smul_inl]; exact after_two w a _
  | inr a => rw [Sum.smul_inr]; rfl

variable {w : StepTree} {sc D : Finset ℕ} {x : Input} {p : Owned}
  {Q : Set (Unit × Owned)}
  {J : Set (Input × Owned)}
  {J' : Set ((Unit ⊕ Unit) × Owned)}
  {d : Unit ⊕ Unit → (thr ℕ).Tr (Unit ⊕ (Unit ⊕ Unit))}

-- Any target satisfying the original square, with the original exit post.
theorem feedback (sq : Square (poolEqRuns ℕ) Q J J' sc (body w) d phase)
    (bound : sc ∪ supp x ⊆ D) (mem : (x, p) ∈ Machine.namesPost J D) :
    (poolEqRuns ℕ).Rel (Machine.namesPost Q) (fun _ => ∅) D
      (Tree.dagger (body w) x) (Tree.dagger d (phase x)) p := by
  obtain ⟨base, names⟩ := Finset.union_subset_iff.mp bound
  rcases alternative equivariantD16 noInventD16 Heap.w1 localActD16 finiteOutcomes sq
    base (Machine.supports_ret_of_supp names) mem with done | ⟨_, test, _⟩
  · exact done
  exact (no_swap_test w sc J test).elim

end SSA.Designated.SC.Std
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[row]: krishnaswami-unif-runs.md
[law]: krishnaswami-fix-unif-runs.md
[sound]: krishnaswami-sound-runs.md
[contact]: observer-contact.md
[tree]: ../../../../Silmaril/SSA/LocalDivergence/Runs/Tree/Thms.lean
[swap]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Contact/Swap/Thms.lean
[model]: ../../../../Silmaril/SSA/LocalDivergence/Runs/Uniformity/Thms.lean
[label]: ../../../../Silmaril/SSA/LocalDivergence/Runs/Label/Thms.lean
[std]: ../../../../Silmaril/SSA/LocalDivergence/Runs/Thms.lean
[finite]: ../../../../Silmaril/SSA/LocalDivergence/Runs/Defs.lean
[defs]: ../../../../Silmaril/SSA/LocalDivergence/Runs/Uniformity/Defs.lean
[batch]: ../../../../Silmaril/Proofs/SSA/LocalDivergence/Runs/Batch.lean
[fixed]: ../../../../Silmaril/Proofs/SSA/LocalDivergence/Runs/Fixed.lean
[frontier]: ../../../../Silmaril/Proofs/SSA/LocalDivergence/Runs/Frontier.lean
[succ]: ../../../../Silmaril/Proofs/SSA/LocalDivergence/Runs/Successor.lean
[compact]: ../../../../Silmaril/Proofs/SSA/LocalDivergence/Runs/Compact.lean
[arrival]: ../../../../Silmaril/Proofs/SSA/LocalDivergence/Runs/Arrival.lean
[suffix]: ../../../../Silmaril/Proofs/SSA/LocalDivergence/Runs/Suffix.lean
[four]: ../../../../Silmaril/Proofs/SSA/LocalDivergence/Runs/Uniformity.lean
[fresh]: ../../../../Silmaril/Proofs/SSA/Refinement/UniformSwap/Contact/Swap/Fresh.lean
[replace]: ../../../../Silmaril/Proofs/SSA/Refinement/UniformSwap/Contact/Swap/Replace.lean
[advance]: ../../../../Silmaril/Proofs/SSA/Refinement/UniformSwap/Contact/Swap/Advance.lean
[extract]: ../../../../Silmaril/Proofs/SSA/LocalDivergence/Runs/Extract.lean
