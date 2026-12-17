# A loop simulation that erases an unknown number

**Overwriting an unknown number loses information. The one-round
equation still implies equality of the loops**, even with forks,
locks and unbounded feedback. The converted program carries only the address.
Neither program needs to save the old contents at runtime.

[Neel Krishnaswami][notice], *ssa-v2*, `notes/concurrent/ghost.md`,
lines 237–283 and case (c), lines 315–331 at
`40205948d21147ae5b2b42aff969102051e0c930`.
These are new proofs in his [SC order on runs][orders]. See the
[effect and outcome alternatives][confined] and the [three finite
observations][finite] for the scope of the general question.

## Apply the heap theorem

Use [`SSA.Designated.SC.Std.PrivateStore.overwrite`][heap]. Let
`h = put j`. The entry parameter `x` is a location. [`numeric`][defs]
requires that the owned heap contain a number at `x`. The new
invariant `holds j` requires the number `j` there. Other owned
cells, tokens and obligations are unrestricted.

1. Give partial validities for the common exit `e` and both bodies.
   Each body can exit at `K` or feed back at its own invariant.
2. Check [`UniformDer.Square`][square] at `numeric`. With `;`
   for stoup substitution, this is `t ; edge h ≃ h ; u`.
   `edge h` passes through exits and converts only backedges.
3. Obtain `fix e t ≃ h ; fix e u` at `numeric`. This compares
   completions, observer reachability, autonomous divergence,
   infinitely many marks and joint deadlock for all admitted inputs.

There is no determinacy, rank or confinement premise on either
body. The type permits a different old number at each backedge.
The original conversion is local, total, silent and has one outcome.
`no_inverse` proves that **no partially valid label from `holds j`
back to `numeric`** can make the original round trip equal identity,
even if that label uses threads. On a cell holding `j`, any such
label would have to equal both `put 0` and `put 1`. Their final
heaps differ. Thus the [reversible rule][factor] does not apply
directly to this conversion.

## Why an auxiliary parameter suffices

The general [`SSA.LoopConversion.Labels.with_backup`][rule] takes
the same square. Use a third entry type `Z` and partially valid
labels `a` from the original type to `Z` and `r` back. Check two
equations and one condition on a projection `π`.

| Check | Standard heap witness |
| --- | --- |
| `a ; r ≃ id` at the original type | `stash_restore`. Read the number, write `j`, pass the address and number, then restore the number. |
| `r ; h ≃ π` at `Z` | `restore_put`. At `saved j`, restoring and writing `j` again equals dropping the saved number. |
| `π.Pure` and `π.KeepsNames Z` | `drop_pure`, `drop_names`. Numbers have empty support. The owned heap and the projected parameter both name the address. |

The [proof][proof] derives `a ; π ≃ h`. The auxiliary body is
`r ; t ; edge a`. By [rolling feedback and cancelling the old
round trip][factor], its loop after `a` equals the original loop.
Composing the original square with `r` gives the projected square
for this auxiliary body and `u`. Krishnaswami’s
[name-preserving uniformity on runs][unif] compares the **whole**
loops. This avoids passing from separate finite witnesses to a
single infinite witness.

For another equality supply `E.UnifN`, equivariance and W1. The
general rule requires partial validity of `h`, but no separate
silence or multiplicity test. The two equations are substantive
extra hypotheses. Neither an inverse for `h` nor a second round
trip `r ; a ≃ id` is required.

This settles a class of irreversible changes of the part.
It does not settle case (c) from just silence, totality, absence
of thread formers and a single outcome. In particular a saved
pointer could carry a name absent from the environment, projected
parameter and new part. For this case, see [the exact marked-move
test for overwriting a pointer](loop-pointer.md). The conclusion is semantic. No new syntactic law is postulated.

## Run the clients

Save as `Numeric.lean`. Every initial number gives the same
address and singleton heap. The code also verifies the conversion
conditions and the failure of inversion.

```lean
module
import Silmaril.SSA.LoopConversion.Thms

namespace SSA.Designated.SC.Std.PrivateStore
open LoopConversion Designated.Ref SSA.Std
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

example (j : ℕ) (x : A) (i : ℕ) :
    (model A).Mt.Exits (Labels.base (put j) () x) (Heap.single x (.num i))
      ∅ x (Heap.single x (.num j)) := by
  rw [put_base, Store.write_exit (by simp)]
  exact ⟨rfl, by simp [Heap.single, set_set]⟩

example (j : ℕ) : CValidLabT (holds (A := A) j) (put j) numeric ∧
    Labels.Single (numeric (A := A)) (put j) ∧ Labels.SilentAt done (numeric (A := A)) (put j) :=
  ⟨numeric_total j, numeric_single j,
    Labels.silent_of_private equivariantD16 noInventD16 Heap.w1 localActD16
      Store.bridge.i0 (put_private j) (numeric_total j)⟩

example (j : ℕ) (r : Label (A := A) loc loc) (vr : CValidLab numeric r (holds j)) :
    ¬ CEqLab (PoolOrders.SC.Std.poolEq A) numeric ((put j).ssubst r) .stoup numeric :=
  no_inverse j r vr

end SSA.Designated.SC.Std.PrivateStore
```

Save as `Joined.lean`. The old loop jumps back immediately.
The new one overwrites the cell with zero and then repeatedly
[forks and joins a fresh child][fork]. The client checks the
square using the fork–join law on runs and applies `overwrite`.
The store changes the heap whenever the initial number is nonzero.
Both loops can run forever without returning the cell to an observer.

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

private theorem back (J : LTyR (thr A).parts [] loc) :
    CValidLab (.prod output J) (.snd .stoup : Label (.prod done loc) loc) J :=
  (CEqLab.refl (E := PoolOrders.SC.Std.poolEq A) equivariantD16 Heap.w1
    (SafeRel.ValidLab.stoup (R := scPart (thr A)) scPart_ret (.prod output J))).snd.left

private theorem fork_round :
    CEqLab (PoolOrders.SC.Std.poolEq A) (.prod output (holds 0)) body (.snd .stoup) (holds 0) := by
  intro γ x q hq D hd hp
  have a := validLabel_of_der (typing (A := A)).toCDer γ x q hq D hd hp
  have b := back (holds 0) γ x q hq D hd hp
  have env := Finset.subset_union_left.trans hd
  refine ⟨a.names equivariantD16 Heap.w1 env hp, b.names equivariantD16 Heap.w1 env hp, ?_⟩
  let c := child (A := A) (Γ := [.base .loc]) (ξ := (Comp.all9BA []).c)
  let r : CTm (thr A) [.base .loc] (Comp.all9BA []).c (.prod done loc) .reg :=
    .app (.snd .stoup) (.var .z)
  have seq : Tree.bind (c.den (γ, x)) (fun _ => r.den (γ, x)) = Tree.ret (.inr x) := by
    unfold r c child
    simp only [CTm.den]
    lg_simp
    rw [Tree.ret_bind, val_var_z]
  have h := poolLawR_forkJoin (T := thr A) equivariantD16 Heap.w1
    ((nothing (Γ := [.base .loc])).at (γ, x)) ((nothing (Γ := [.base .loc])).at (γ, x))
    (c.den (γ, x)) (r.den (γ, x)) (CTm.den_childStops c _)
  rw [← den_forkJoin, seq] at h
  exact h D q.1 hp
    (a.weaken (Finset.Subset.refl D) (fun _ _ _ => Set.subset_univ _) (fun _ _ _ => subset_rfl))
    (b.weaken (Finset.Subset.refl D) (fun _ _ _ => Set.subset_univ _) (fun _ _ _ => subset_rfl))

example : CEqLab (PoolOrders.SC.Std.poolEq A) output (.fix .stoup (.snd .stoup))
    ((put 0).ssubst (.fix .stoup body)) numeric := by
  refine overwrite 0 (SafeRel.ValidLab.stoup (R := scPart (thr A)) scPart_ret output)
    (back numeric) fork_round.left ?_
  have h := fork_round.symm.slet (CEqLab.refl equivariantD16 Heap.w1 (numeric_total (A := A) 0).forget)
  intro γ x q hq D hd hp
  rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab]
  change RelAt _ _ _ _ (Tree.bind (Tree.ret (Sum.inr x : Unit ⊕ A)) _) _ _
  rw [Tree.ret_bind]
  change RelAt _ _ _ _ (((put 0).ssubst (.snd .stoup)).den γ x) _ _
  rw [CTm.den_ssubst_lab]
  exact h γ x q hq D hd hp

end
end SSA.Designated.SC.Std.PrivateStore
```

From the repository root run

```sh
m=Silmaril.SSA.LoopConversion.Thms
make check CHECK_TARGETS="+$m"
lake build --wfail +Silmaril.SSA.Refinement.UniformReserve.Fork.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true Numeric.lean
lake env lean -DautoImplicit=false -DwarningAsError=true Joined.lean
lake env leanchecker --fresh "$m"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 LoopConversion
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[orders]: ../krishnaswami-pool-orders.md
[confined]: loop-conversion.md
[finite]: loop-cuts.md
[factor]: loop-factor.md
[heap]: ../../../../Silmaril/SSA/LoopConversion/Backup/Thms.lean
[defs]: ../../../../Silmaril/SSA/LoopConversion/Backup/Defs.lean
[rule]: ../../../../Silmaril/SSA/LoopConversion/Backup/Rule.lean
[square]: ../../../../Silmaril/SSA/Refinement/UniformDer/Local/Defs.lean
[proof]: ../../../../Silmaril/Proofs/SSA/LoopConversion/Backup.lean
[unif]: ../../../../Silmaril/SSA/KrishnaswamiPoolContexts/Thread/PoolUnifEqR/Thms.lean
[fork]: ../../../../Silmaril/SSA/Refinement/UniformReserve/Fork/Thms.lean
