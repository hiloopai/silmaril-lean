# Changing an owned cell between threaded loop rounds

**A reversible change of representation commutes with feedback.**
Test [Neel Krishnaswami’s][notice] one-round square and both round
trips at their respective input types. The two maps can write.
The bodies may fork, synchronize, choose, allocate or diverge.
The conclusion includes all five [SC run observations][order].

This gives another sufficient condition for *ssa-v2*,
`notes/concurrent/ghost.md`, case (c), lines 315–331 at
`40205948d21147ae5b2b42aff969102051e0c930`. These are new
semantic proofs. The note asks for a silent, terminating
conversion with no thread formers, with one outcome for the
reverse comparison. **Those conditions alone for a genuinely
part-changing conversion and arbitrary threaded bodies remain
open.** See the [two directions and effect alternatives][local]
for confined bodies. An [auxiliary parameter][backup] also allows
**irreversible** overwrites. A [decreasing source variant][variant]
is another independent criterion.

## Which equations suffice?

Use `SSA.LoopConversion.Labels`. Write `h` for the conversion,
`t` and `u` for the old and new bodies. Read `a ; b` as
`a.ssubst b`. [`edge h`][edge] applies `h` to backedges only.
All three [rules][factor] compare `fix e t` with `h ; fix e u`
for a common exit `e`.

| Rule | Equations to check | Partial validities to supply |
| --- | --- | --- |
| `factored` | Find a label `b` on new entries that exits or returns an **old** entry. Show `t ≃ h ; b` on old entries and `b ; edge h ≃ u` on new entries. | `e, h` |
| `reversible` | The [square][square] `t ; edge h ≃ h ; u`. A map `p` back with `h ; p ≃ id` on old entries and `p ; h ≃ id` on new entries. | `e, t, u, h, p` |
| `wrap` | Set `u = p ; t ; edge h`. Check only `h ; p ≃ id`. | `e, t, h, p` |

These are equations of labels at their part assertions. The second
rule uses `b = p ; t`. Cancel the old round trip before `t`. On
new entries use the square after `p` and cancel the new round trip
before `u`. In [case (b)][pure] the map back is pure and there is
a square for that map. Here the square is for the forward map.
Neither map needs to be pure. Even their totality, number of
outcomes and preservation of names need no separate check.

## Why it covers infinite runs

[`slide`][factor] is an identity of Krishnaswami’s entire trees,
`(h ; b)† = h ; (b ; edge h)†`. On continuations let `F` prepend
`h`, and let `G` run `b`, returning on exit and continuing on
feedback. The unfolding operators are `F ∘ G` and `G ∘ F`.
Applying `F` to the second least fixed point gives a fixed point
of the first. Applying `G` to the first gives a fixed point of
the second. [Leastness][least] in both directions and monotonicity
of `F` prove the identity. This is the rolling law, a special
case of [dinaturality][dinat].

`slide_den` then includes the common exit. The [proof][proof]
uses congruence of feedback and sequencing in the chosen
`Designated.SC.EqSem`, equivariance of the base machine and W1.
It needs no outer uniformity law, compactness argument, exchange
of quantifiers on finite prefixes or progress assumption.
Instantiating the equality with `PoolOrders.SC.Std.poolEq` retains
joint deadlock, autonomous divergence and infinitely many marked
observer moves as well as finite exits and observer reachability.

## Standard heap

[`put j`][put] writes `j` at its input location and returns that
location. `holds i` requires the owned heap to contain `i` there.
Other cells, thread and lock tokens and the obligation are arbitrary.
[The heap API][reset] proves totality, one outcome and a stable
footprint. `undo i j` compares `put j ; put i` with the identity
in the run order. It uses the overwrite law, the [changing-frame
theorem][local] for the two writes and framing for the actual tokens.
The individual writes change the part when the numbers differ.
`no_pure` proves **no** pure label from one invariant to the
other is partially valid. A singleton heap has no alternative
address at which the required number could already be present.

Save as `Reset.lean`.

```lean
module
import Silmaril.SSA.LoopConversion.Thms

namespace SSA.Designated.SC.Std.PrivateStore
open LoopConversion Designated.Ref
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

example (l : A) :
    (model A).Mt.Exits (Labels.base (put 1) () l) (Heap.single l (.num 0))
      ∅ l (Heap.single l (.num 1)) := by
  rw [put_base, Store.write_exit (by simp)]
  simp [SSA.Std.set_single]

example (p : Label (A := A) loc loc) (pure : p.Pure) :
    ¬ CValidLab (holds 0) p (holds 1) :=
  no_pure (by decide) p pure

example (t u : Label (A := A) (.prod done loc) loc)
    (a : CValidLab (.prod output (holds 0)) t (holds 0))
    (b : CValidLab (.prod output (holds 1)) u (holds 1))
    (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq A) output (holds 0) (holds 1) t u (put 1)) :
    CEqLab (PoolOrders.SC.Std.poolEq A) output (.fix .stoup t)
      ((put 1).ssubst (.fix .stoup u)) (holds 0) :=
  Labels.reversible SSA.Std.equivariantD16 Heap.w1
    (SafeRel.ValidLab.stoup (R := scPart (thr A)) scPart_ret output) a b
    (put_total 0 1).forget (put_total 1 0).forget (undo 0 1) (undo 1 0) sq

end SSA.Designated.SC.Std.PrivateStore
```

## Fork and join on every round

Save as `Fork.lean`. The old body creates a child with empty
ownership, joins it, and jumps back with the same address.
The new loop writes 1 before entry and on each backedge, resetting
to 0 before running the old body. [`remove_writes`][reset] proves
these extra writes can all be deleted. The client uses an existing
[typing for fork and join][fork] and requires no premise about
one round or the whole loop.

```lean
module
import Silmaril.SSA.LoopConversion.Thms
import Silmaril.SSA.Refinement.UniformReserve.Fork.Thms

namespace SSA.Designated.SC.Std.PrivateStore
open Designated.Ref SSA.Std LoopConversion UniformReserve
open scoped ProdAlg

noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A]

def body : Label (A := A) (.prod done loc) loc :=
  .lam (forkSkip (.app (.snd .stoup) (.var .z)))

private theorem typing : Fixed A (.lab .part (.prod output (holds 0)) body (holds 0)) := by
  refine CDerOn.lam (𝓔 := eff A) (ε := Fx.none) (.inr rfl) .part ?_
  refine forkSkip_ty (ξ := (Comp.all9BA []).c) (r := .app (.snd .stoup) (.var .z)) ?_
  have lab : Fixed A (.lab (ξ := (Comp.all9BA []).c) .part
      ((LTyR.prod output (holds 0)).wk (A := (.base .loc : sigD16.Ty))) (.snd .stoup) (holds 0).wk) :=
    .snd (.inr rfl) .part (.stoup (.inr rfl) .part)
  have app := CDerOn.app (𝓔 := eff A) (ε := Fx.none) (.inr rfl) .part lab (.var .z) (Fx.le_refl _)
  refine .conseq (.inr rfl) .part app ?_
  lg_simp
  intro γ q h
  change q.1.1.val ((thr A).parts.val (.var .z) γ) = _
  rw [Designated.Ref.val_var_z]
  exact h

example :
    CEqLab (PoolOrders.SC.Std.poolEq A) output (.fix .stoup body)
      ((put 1).ssubst (.fix .stoup (((put 0).ssubst body).ssubst (Labels.edge (put 1))))) (holds 0) :=
  remove_writes 0 1 (SafeRel.ValidLab.stoup (R := scPart (thr A)) scPart_ret output)
    (validLabel_of_der typing.toCDer)

end
end SSA.Designated.SC.Std.PrivateStore
```

From the repository root run

```sh
m=Silmaril.SSA.LoopConversion.Thms
make check CHECK_TARGETS="+$m"
lake build --wfail +Silmaril.SSA.Refinement.UniformReserve.Fork.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true Reset.lean
lake env lean -DautoImplicit=false -DwarningAsError=true Fork.lean
lake env leanchecker --fresh "$m"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 1 LoopConversion
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[order]: ../krishnaswami-pool-orders.md
[local]: loop-conversion.md
[variant]: uniform-derivations.md
[edge]: ../../../../Silmaril/SSA/LoopConversion/Factor/Defs.lean
[factor]: ../../../../Silmaril/SSA/LoopConversion/Factor/Thms.lean
[square]: ../../../../Silmaril/SSA/Refinement/UniformDer/Local/Defs.lean
[pure]: loop-retraction.md
[least]: ../../../../Silmaril/SSA/Krishnaswami/Tree/Dagger/Thms.lean
[dinat]: ../../../../Silmaril/SSA/Krishnaswami/Seg/Dinat/Thms.lean
[proof]: ../../../../Silmaril/Proofs/SSA/LoopConversion/Factor.lean
[put]: ../../../../Silmaril/SSA/LoopConversion/Reset/Defs.lean
[reset]: ../../../../Silmaril/SSA/LoopConversion/Reset/Thms.lean
[fork]: ../../../../Silmaril/SSA/Refinement/UniformReserve/Fork/Thms.lean
[backup]: loop-backup.md
