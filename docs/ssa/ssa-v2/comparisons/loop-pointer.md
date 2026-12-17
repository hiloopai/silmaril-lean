# What happens when a loop overwrites a pointer?

**Under the one-round equation, the converted loop adds no
observations.** This holds for a standard store of a fixed number
over any owned value. Equality follows if all names of the old
value still occur in the updated part. When a name disappears,
there is an exact test for equality using the original
body, the common exit and infinitely many marked observer moves.
[Equality also holds when the converted round is local](loop-heap-coverage.md),
even if each round loses a different private name.

[Neel Krishnaswami][notice], *ssa-v2*, `notes/concurrent/ghost.md`,
lines 237–283 and case (c), lines 315–331 at
`40205948d21147ae5b2b42aff969102051e0c930`.
These are new proofs for his [SC order on runs][orders].
They extend the [numeric overwrite][backup] and use the published
[uniformity results][unif] for pure maps.

## Which programs and parts?

Use [`SSA.Designated.SC.Std.PrivateStore`][api]. The closed label
`h = put j` takes a location `x`, writes `j` there and returns
`x`. Let `M` be **any** initial label type at which `x` is in
the domain of the owned heap. This is [`HasCell M`][own].
[`put_owned`, `put_owned_single` and `put_private`][act] give
totality, one outcome including the heap, and locality with stable
frame compatibility. In particular [one-way silence][cuts] holds.

Assume partial validity of the common exit `e` and the bodies
`t` and `u` at `M` and `holds j` respectively. Check the
**two-way** round equation `t ; edge h ≃ h ; u` at `M`.
Here `;` is stoup substitution and `edge` converts backedges
only. The bodies may use threads or make nondeterministic choices.
There is no termination or empty-token hypothesis on them.
See [the directional store rule](loop-flush.md) when only one
half of the round equation is available.

| Theorem | Conclusion about `X = fix e t` and `Y = h ; fix e u` |
| --- | --- |
| `overwrite_forward` | `Y ≤ X` for all five tests, including infinite runs and joint deadlock. |
| `overwrite_retained` | `X ≃ Y` if [`Retained M j`][defs]. In particular `retained_of_domain` suffices when every stored pointer refers to an owned location. |
| `overwrite_iff_no_marked` | `X ≃ Y` exactly when no forgotten name can be isolated by marks in the auxiliary loop below. |

`Retained` means that after setting the cell to `j`, the support
of the **heap and tokens together** covers the support of the old
value. The name might occur at another address, in another stored
pointer or in a token. `retained_iff` shows that this is exactly
the name check on the auxiliary projection. Failure of this check
alone does not show a behavioral difference.

## A necessary and sufficient test

At [`snapshot M j`][defs], the parameter is `(x, v)`, the cell
holds `j`, and writing `v` back would re-establish `M` with the
same tokens and obligations. The auxiliary loop restores `v`,
runs the original body, then on feedback reads the new value and
overwrites the cell again. Its retained parameter includes the
value just read. Its exit is `e`.

To refute the loop equation, exhibit an admitted auxiliary input
and a name in it absent from the environment, projected parameter
and part. The [marked isolation test][signal] requires **one fixed
good pool and observer**. They must admit infinitely many marks
with that thread and admit no such run after *any* fresh replacement
of the name in that thread’s input. Each replacement also extends
the set of known names. The part and the other threads stay fixed.
This criterion does not mention `u`. The theorem does not claim an
isolating example exists on the standard heap.

## Reduction for other conversions

The [general rule][rule] uses a partially valid save `a` to an
auxiliary type `Z` and restore `r` back. Require `a ; r ≃ id`
and `r ; h ≃ π`. Set `b = r ; t ; edge a`.

- `Labels.backup_iff` proves `X ≃ Y` **iff**
  `fix e b ≃ π ; fix e u` at `Z`. It needs neither the square
  nor purity. Rolling `r` through feedback places `a ; r` at
  each backedge, so `fix e b ≃ r ; X`. Rolling the other way
  gives `X ≃ a ; fix e b`. No equation for `r ; a` is needed.
- `Labels.backup_square` transfers the original round equation to
  the auxiliary one. For a pure `π`, [`backup_forward` and
  `backup_iff_no_isolation`][tests] apply without a name check.
  Isolation may involve autonomous divergence or infinitely many
  marked moves. `backup_iff_no_marked` needs finite internal
  branching modulo renaming, which [the standard machine][branch]
  supplies. Observer branching remains unrestricted.

The [proof][proof] uses the switched equality throughout the
effectful reduction. For the pure square,
[`RunUniformity.feedback_iff_pool`][typed] justifies using the
four-test [marked criterion][marked]. This step depends on the
square. Nothing identifies the two orders on arbitrary programs
or exchanges witnesses for finite prefixes with a witness for a
whole infinite run.

**Open boundary.** We do not derive the auxiliary equations for
every silent, terminating, single-outcome conversion without thread
formers. For a standard overwrite that erases a private name,
the isolation test remains open here for arbitrary threaded
converted rounds without a local representative.

## Run the client

Save as `Pointer.lean`. The two-cell case keeps the pointer target
and its contents. A singleton heap loses the target's name on
overwrite, yet the equation holds for immediate backedges. The
last example accepts arbitrary valid threaded bodies.

```lean
module
import Silmaril.SSA.LoopConversion.Thms

namespace SSA.Designated.SC.Std.PrivateStore
open Designated.Ref SSA.Std Nom SepAlg LoopConversion
open scoped ProdAlg

noncomputable section

local instance : SepAlg (Tok ℕ (thr ℕ).Fml) :=
  (inferInstance : NomSepAlg ℕ (Tok ℕ (thr ℕ).Fml)).toSepAlg

-- Every admitted cell contains a pointer, possibly to an unowned location.
def pointer (resident : Bool) : LTyR (thr ℕ).parts [] loc :=
  .arr _ ⟨fun γ => {q | ∃ y, q.1.1.val γ.2 = some (.name y) ∧
    (resident = true → y ∈ q.1.1.dom)}, fun π γ q ⟨y, v, h⟩ => by
      refine ⟨π y, ?_, fun e => smul_mem_dom.mpr (h e)⟩
      change (π • q.1.1).val (π γ.2) = _
      simp [v]⟩ Fx.none

private theorem own (b : Bool) : HasCell (pointer b) :=
  fun _ _ _ ⟨_, v, _⟩ => Heap.mem_dom_of_eq_some v

example (b : Bool) : Labels.Single (pointer b) (put 0) ∧ Labels.SilentAt done (pointer b) (put 0) :=
  ⟨put_owned_single 0 (own b),
    Labels.silent_of_private equivariantD16 noInventD16 Heap.w1 localActD16 Store.bridge.i0
      (put_private 0) (put_owned 0 (own b))⟩

private theorem keep : Retained (pointer true) 0 := by
  apply retained_of_domain
  rintro γ l q ⟨a, v, h⟩ y e
  have eq := Val.name.inj (Option.some.inj (e.symm.trans v))
  exact eq ▸ h rfl

-- The guard fails if 1 occurs only as a value in cell 0.
private theorem lost : ¬ Retained (pointer false) 0 := by
  let q : LPart ℕ (Heap ℕ) (thr ℕ).Fml := ((Heap.single 0 (.name 1), emp), Obs.none)
  have hq : q ∈ (pointer false).at () 0 := ⟨1, single_val_self _ _, by simp⟩
  intro guard
  have e := guard () 0 q hq (.name 1) (single_val_self _ _)
  change supp (𝔸 := ℕ) (Val.name 1) ⊆ supp (𝔸 := ℕ) ((Heap.single 0 (.name 1)).set 0 (.num 0), q.1.2) at e
  have eq : (Heap.single 0 (.name 1) : Heap ℕ).set 0 (.num 0) = Heap.single 0 (.num 0) := set_set ..
  rw [eq, Val.supp_name, supp_prod] at e
  have empty : supp (𝔸 := ℕ) (emp : Tok ℕ (thr ℕ).Fml) = ∅ :=
    Finset.subset_empty.mp (supp_subset fun π _ => NomSepAlg.smul_emp π)
  simp [q, empty, Heap.supp_eq, Heap.rng, Heap.single, Heap.empty, Heap.set_val, Val.names] at e

-- Nevertheless the equation holds with immediate backedges.
example : ¬ Retained (pointer false) 0 ∧
    CEqLab (PoolOrders.SC.Std.poolEq ℕ) output (.fix .stoup (.snd .stoup))
      ((put 0).ssubst (.fix .stoup (.snd .stoup))) (pointer false) := by
  refine ⟨lost, Labels.immediate equivariantD16 noInventD16 Heap.w1 localActD16 Store.bridge.i0
    (SafeRel.ValidLab.stoup (R := scPart (thr ℕ)) scPart_ret output)
    (put_owned 0 (own false)) (put_private 0) ?_⟩
  exact fun _ _ q h => ⟨q.2, h⟩

-- A pointer to a second owned cell meets the guard. The store leaves that cell alone.
example :
    let w := (Heap.single (1 : ℕ) (.num 5)).set 0 (.name 1)
    ((w, emp), Obs.none) ∈ (pointer true).at () 0 ∧
    (model ℕ).Mt.Exits (Labels.base (put 0) () 0) w ∅ 0 (w.set 0 (.num 0)) ∧
    (w.set 0 (.num 0)).val 1 = some (.num 5) := by
  refine ⟨⟨1, by simp [Heap.set_val], by simp⟩, ?_, by simp [Heap.set_val, single_val_self]⟩
  rw [put_base, Store.write_exit (by simp)]
  exact ⟨rfl, rfl⟩

variable {t u : Label (A := ℕ) (.prod done loc) loc}
  (vt : CValidLab (.prod output (pointer true)) t (pointer true))
  (vu : CValidLab (.prod output (holds 0)) u (holds 0))
  (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq ℕ) output (pointer true) (holds 0) t u (put 0))

include vt vu sq in
example : CEqLab (PoolOrders.SC.Std.poolEq ℕ) output (.fix .stoup t) ((put 0).ssubst (.fix .stoup u))
    (pointer true) :=
  overwrite_retained 0 (own true) (SafeRel.ValidLab.stoup (R := scPart (thr ℕ)) scPart_ret output)
    vt vu sq keep

end
end SSA.Designated.SC.Std.PrivateStore
```

From the repository root run

```sh
m=Silmaril.SSA.LoopConversion.Thms
make check CHECK_TARGETS="+$m"
lake env lean -DautoImplicit=false -DwarningAsError=true Pointer.lean
lake env leanchecker --fresh "$m"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 1 LoopConversion
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[orders]: ../krishnaswami-pool-orders.md
[backup]: loop-backup.md
[unif]: run-uniformity.md
[cuts]: loop-cuts.md
[own]: ../../../../Silmaril/SSA/LoopConversion/Reset/Defs.lean
[act]: ../../../../Silmaril/SSA/LoopConversion/Reset/Thms.lean
[api]: ../../../../Silmaril/SSA/LoopConversion/Backup/Thms.lean
[defs]: ../../../../Silmaril/SSA/LoopConversion/Backup/Defs.lean
[signal]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Entry/Defs.lean
[rule]: ../../../../Silmaril/SSA/LoopConversion/Backup/Rule.lean
[tests]: ../../../../Silmaril/SSA/LoopConversion/Backup/Obstruction.lean
[branch]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Choices/Thms.lean
[proof]: ../../../../Silmaril/Proofs/SSA/LoopConversion/Backup.lean
[typed]: ../../../../Silmaril/SSA/Refinement/RunUniformity/Typed/Thms.lean
[marked]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Branching/Thms.lean
