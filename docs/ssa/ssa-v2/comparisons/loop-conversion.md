# Moving a loop’s private stores to its exits

[Neel Krishnaswami][notice] asks in *ssa-v2* whether a loop can change
representation by a computation that writes to its own part.
**Yes for confined model trees**, even in the presence of changing
frames and infinite runs. [`Store.delay`][store] proves the proposed
heap optimization. [`simulation`][rule] is the general two-way rule
in this fragment. These are new proofs using his semantics.

The source is `notes/concurrent/ghost.md` at
`40205948d21147ae5b2b42aff969102051e0c930`.
Case (c), lines 315–331, is unchanged from
`160b170496130716d9d78849209f18feb0a1a2ce`. The
[switched SC order][orders] uses [`Pool.LeRet` and `EquivRet`][pool].
It tests complete exits, observer reachability, autonomous divergence
at an observer state, infinitely many marked moves and joint deadlock.
It also requires validity of both sides.

## What does one round buy?

Write `c`, `d` for the original and converted bodies, `m` for the
conversion, `†` for feedback and `hat m` for conversion on the
backedge only. Test the indicated direction at **every** original
entry and owned heap satisfying the invariant. In the [API][rule],
`Below` uses the run order at the names of the fixed parameters, the
entry and the heap. Observers may know more names.

| Source lines | Round premise and multiplicity | Conclusion |
| --- | --- | --- |
| 249–253, 319–320 | `m ; d ≤ c ; hat m`, any number of results | `forward` gives `m ; d† ≤ c†`. |
| 254–256, 322–324 | `c ; hat m ≤ m ; d`, any number | `backward_exit` transfers every completed solo run. By `backward_iff_div`, full reverse inclusion holds exactly when any possible original divergence has a converted entry with a divergent loop. |
| 262, 319–320 | Same reverse premise, `OneOut` for `m` | `backward` gives `c† ≤ m ; d†`. With both round directions, `simulation` gives equality. |
| 262–265 | Forward premise, `OneOut` for each original round | `deterministic` gives equality even for a many-result conversion and a possibly divergent original loop. Progress of the new round follows from the model hypotheses. |
| 269–283 | No round premise | `silent` proves `m ; ⊥ ≃ ⊥`, including the direction `m ; ⊥ ≤ ⊥` that defines silence. |

The note discusses the effect alternatives `det(εₕ)` and
`det(ε) ∧ nb(ε′)`. Here the conditions are semantic.
[`OneOut`][one] allows either divergence alone or one nominal exit
with no divergence. For a terminating conversion it fixes **both**
the returned entry and its final heap. The second proof uses a
possible outcome of the new body at each fixed converted entry. Its
forward match exhausts the old round’s outcomes. There is no appeal
to determinacy of a terminating whole loop.

## Why the infinite tests work

- [`StableAct`][actions] requires locality, no fresh binders and no
  newly compatible frame after a step. Locality on a safe part lets
  an old frame stay. The contents can change. Both [bodies][body]
  have supported denotations, are safe on their own parts and
  preserve their invariants on backedges. The conversion is also
  safe, cannot diverge and establishes the new invariant.
- [`project`, `exits`, `covers`, `divAt`, `infs`][frames] move the
  observer beside the entry part. For infinitely many marks the
  proof carries the residual mixed run and frame compatibility
  through **each next mark**. [`leRet_iff`][order] then reduces the
  five pool tests to solo exit and divergence inclusion. The
  [bridge][bridge] uses W1, equivariance, no invention of names,
  equivariant formulas and I0 (no defined empty response set).
- [`match_div`][rounds] uses Krishnaswami’s coinductive
  `LoopDiverges`. It keeps a pair of entries, their possibly
  different parts and the remaining divergent run. A body diverges
  or makes a backedge to another related pair. This includes
  infinitely many immediate jumps. No bound on rounds, fairness
  or inference from separate finite-prefix witnesses is needed.

## Scope

These are semantic equations of `Tree.thrF` embeddings at empty
thread and lock tokens. Only the computations being compared must
be confined. The observers are arbitrary named pool environments.
The note only rules out thread formers in the conversion. The
proof also restricts the bodies and excludes fresh allocation,
deallocation and synchronization inside them. It does not derive a
new syntactic rule, a general hiding or replacement principle, or
soundness from silence alone.

Two boundaries matter. With many conversion results,
[the sequential countdown][choice] satisfies a round equation but
loses divergence. With arbitrary fork bodies, even a pure conversion
that forgets a private name can lose [infinitely many marks][names].
That example changes no heap. Neither example refutes the
part-changing, single-outcome case on the standard heap. See also
[case (b)][retract] for a conversion with a pure map back.

## Run the heap example

The eager computation first writes 1 over 0 and writes the next
parameter at every backedge. The deferred computation writes only
on exit. With `false` it makes one backedge and writes 2. With
`true` it alternates forever. `Store.delay` works for any
supported parameter update and value function, with any initial
contents of the owned cell and arbitrary other owned cells.

Save the following as `Client.lean`.

```lean
module
import Silmaril.SSA.LoopConversion.Thms

namespace SSA.LoopConversion.Store
open Nom SepAlg Designated.SC.Std
open scoped ProdAlg

local instance : SepAlg (Tok ℕ (thr ℕ).Fml) :=
  (inferInstance : NomSepAlg ℕ (Tok ℕ (thr ℕ).Fml)).toSepAlg

abbrev Phase := Unit ⊕ Unit

def value : Phase → Val ℕ
  | .inl _ => .num 1
  | .inr _ => .num 2

def step (forever : Bool) : Phase → Unit ⊕ Phase
  | .inl _ => .inr (.inr ())
  | .inr _ => if forever then .inr (.inl ()) else .inl ()

noncomputable abbrev heap : Heap ℕ := Heap.single 0 (.num 0)
abbrev start : Phase := .inl ()

example (b : Bool) :
    Pool.EquivRet (model ℕ).Mt (thr ℕ).sem ({0} ∪ supp start ∪ supp heap)
      (Tree.thrF (Tree.dagger (deferred 0 value (step b)) start))
      (Tree.thrF (Tree.bind (flush 0 value start) (Tree.dagger (eager 0 value (step b)))))
      (heap, emp) := by
  apply delay (by simp) _ _ (by simp [heap])
  · rintro π _ (_ | _) <;> rfl
  · rintro π _ (_ | _) <;> cases b <;> rfl

example : (model ℕ).Mt.Exits (flush 0 value start) heap ∅ start (heap.set 0 (.num 1)) ∧
    heap.set 0 (.num 1) ≠ heap := by
  refine ⟨(write_exit (by simp [heap])).mpr ⟨rfl, rfl⟩, ?_⟩
  intro eq
  have h := congrArg (fun w : Heap ℕ => w.val 0) eq
  simp [heap, Heap.set_val, Heap.single] at h

example : (model ℕ).Mt.Exits (Tree.dagger (deferred 0 value (step false)) start)
    heap ∅ () (heap.set 0 (.num 2)) := by
  let c := deferred 0 value (step false)
  rw [Tree.dagger_of_silent_step (show c start = Tree.ret (.inr (.inr ())) from rfl),
    Tree.dagger_fix]
  change (model ℕ).Mt.Exits (Tree.bind (write 0 (.num 2) (Sum.inl ()))
    (Sum.elim Tree.ret (Tree.dagger c))) heap ∅ () _
  rw [write, Tree.bind_node]
  simp only [Tree.ret_bind, Sum.elim_inl]
  exact (write_exit (by simp [heap])).mpr ⟨rfl, rfl⟩

example : (model ℕ).Mt.Diverges (Tree.dagger (deferred 0 value (step true)) start) heap := by
  rw [Tree.dagger_silent (next := Sum.swap) (by rintro (_ | _) <;> rfl)]
  exact Machine.diverges_bot _
end SSA.LoopConversion.Store
```

From the repository root run

```sh
m=Silmaril.SSA.LoopConversion.Thms
make check CHECK_TARGETS="+$m"
lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean
lake env leanchecker --fresh "$m"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 LoopConversion
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[orders]: ../krishnaswami-pool-orders.md
[pool]: ../../../../Silmaril/SSA/KrishnaswamiRunSafety/Thread/PoolLeR/Defs.lean
[one]: ../../../../Silmaril/SSA/Krishnaswami/Run/Behave/Defs.lean
[actions]: ../../../../Silmaril/SSA/LoopConversion/Defs.lean
[frames]: ../../../../Silmaril/SSA/LoopConversion/Frames.lean
[order]: ../../../../Silmaril/SSA/LoopConversion/Order.lean
[body]: ../../../../Silmaril/SSA/LoopConversion/Rounds/Defs.lean
[rounds]: ../../../../Silmaril/SSA/LoopConversion/Rounds/Thms.lean
[bridge]: ../../../../Silmaril/SSA/LoopConversion/Square/Defs.lean
[rule]: ../../../../Silmaril/SSA/LoopConversion/Simulation.lean
[store]: ../../../../Silmaril/SSA/LoopConversion/Store/Thms.lean
[choice]: ../../../../Silmaril/SSA/ExecutionComparison/Choice/Thms.lean
[names]: outer-uniformity.md
[retract]: loop-retraction.md
