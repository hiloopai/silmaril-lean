# Changing a loop’s representation with a pure map back

**Case (b) is derivable with the typing convention of equations §4.1.**
For substitution-closed laws, given the typed premises and the common
exit, exactly one check remains.
Can the new loop be substituted into the forward map at the old entry?
Silmaril proves the equivalence for both law tables. **The displayed
premises alone do not suffice.** One cell gives a counterexample even
when both premise equations have fully typed endpoints.

[Neel Krishnaswami](../../../../NOTICES/KrishnaswamiSSA/README.md)
gives the argument in *ssa-v2*, `notes/concurrent/ghost.md`, lines
293–318 at `160b170496130716d9d78849209f18feb0a1a2ce`. Case (b)
and the typing convention in `notes/concurrent/equations.md` apply
at the [switch](../krishnaswami-run-order.md) and the
[renaming of the pool orders](../krishnaswami-pool-orders.md).
The derivability proofs, the typing test and its counterexample below
are Silmaril’s. The original terms and rules are unchanged.

## What to prove at one iteration

Let `M` describe the old entries and `M'` the new ones. Write `h`
for the conversion to the new representation and `π` for the pure
map back. In `h.ssubst π`, execution starts with `h`. Let `t` and
`u` be the respective loop bodies, with common exit `s`.

1. At `M`, running `h` and then `π` equals the identity jump.
2. At `M'`, run `u` and apply `π` to its backedge only. This must
   equal applying `π` first and running `t`.

With the right endpoint typed, the old loop `x = fix s t` equals `h` followed by the new
loop `y = fix s u`. Uniformity first gives `y = π.ssubst x`.
Putting `h` in front cancels the round trip. There is no requirement
that `π` followed by `h` be the identity.

## Which premises suffice?

Import `Silmaril.SSA.LoopObservation.Thms` and use `SSA.LoopRetraction`.
An [`Endpoint`][typing] is a partial typing allowing different
effect annotations at both interfaces, with the same assertions.
`Endpoint.of_lab` accepts an ordinary partial typing.
`TypedEq` packages two such typings and the equation at the specified
annotations and flag. A bare Lean equation need not supply both typings.

1. Fill in `MapBack` with the five label typings, purity of `π`,
   the typed round trip and the single-round equation above. The
   round-trip typing of `h.ssubst π` is implicit in §4.1. No separate
   typing of either side of the single-round equation is needed.
2. Check only `Endpoint D L (h.ssubst (.fix s u)) M`.
3. Apply [`simulation_iff` or `simulationRun_iff`][typed-api] from
   right to left. Project `.eq` to obtain the literal conclusion with
   the original rule selection, equation flag, contracts, effects and
   user axioms. The converse projects the right typing of `TypedEq`.

| Proof system | Conditions |
| --- | --- |
| `Lockset.Ref.CDerOn` or `RunOrder.Ref.CDerOn` | Use the corresponding `StoupRules`, `Steps R b`, the pure typing rules and `effLab`. Enable `fixUnif`, or `fixUnifN` with `π.KeepsNames M'`. For all rules, `StoupRules.all` takes substitution closure of the laws, which follows from closure of the user axioms. No restriction on `roInv` or either effect transfer. |
| [Earlier syntactic API][api] | With exact typings, `derive` takes [`Composites`][defs] and needs fewer closure premises. `cancel` works with explicit bindings. [S4][s4] supplies the composites when the two map typings omit `roInv`. |
| [SC equality on runs][api] | `onRuns` takes valid labels, both semantic equations, equivariance, no invention of names, W1, locality and `π.KeepsNames M'`. It compares all five observations including joint deadlock. No syntactic substitution premise, I0 or global soundness assumption. |

**How the intermediate typing is obtained.** A pure path preserves the
entire input part, including the thread obligation, at its chosen exit.
`projection` reconstructs a typing using only pure and structural rules,
even if the original proof uses active invariance. It keeps the exit
and drops the entry effect guarantees. For an arbitrary effect algebra,
the grade for joining an unused ghost thread id supplies `Fx.none`.
Existential hiding removes the id. No thread operation is inserted.
`Endpoint.erase` and `eraseRun` put the other premises at common
annotations. S4 can now insert `x` into `π`. Keeping the binding of
`h` explicit avoids a typing of `h.ssubst (π.ssubst x)`. The equation
rule `effLab` restores the requested annotations.

**Why the name check is on the new entries.** Uniformity runs from
the second loop to the first. Each name of an admitted new entry must
occur in the environment, the projected entry or the owned part.
Purity alone does not imply this. See [Krishnaswami’s theorem][unif],
the [general counterexample](outer-uniformity.md) and the
[standard-heap question](run-uniformity.md).

## A forward map that needs read-only invariance

In [`Observation.Example`][ex], both entries require a single cell
holding zero. The exit accepts any part. The projection is identity.
The forward map observes unit on a cell holding **any** number and
jumps. Read-only invariance retains the fact that the number was zero.
`needs_invariance` shows that a partial typing of this map at these
interfaces requires the rule when the laws are substitution-closed.

- For a body that immediately exits, `success` derives the equation.
- For a body that first observes unit on a **zero** cell, `premises`
  and `premisesRun` give both premise equations at either flag, total
  typings of both maps, exit and bodies, and the harmless intermediate
  typings. The conclusion fails even as a bare equation.

The second case violates the test in
[`Observation.necessary` and `necessaryRun`][bound]. At an observation
the continuation must pass the test for every part in the same reply
fiber that fits the local frame. The only cell exhausts the heap.
Replace zero by one. This leaves the first observation enabled but
defeats the second. `first_round` lets the test pass through either
uniformity rule. `no_typing` excludes all modes, exits and effect
algebras. `no_endpoint` also excludes changing the entry effects.
`no_equation` excludes every historical proof, even with arbitrary
specifications and user axioms. The revised proofs embed in that
calculus. No fact about retyping alone is used to exclude equations.

Both programs still agree on runs. The replacement by one belongs to
the typing test. The actual execution leaves the cell unchanged. This client uses
Krishnaswami’s standard SC specifications, effects and axioms.

```lean
module
import Silmaril.SSA.LoopObservation.Thms
import Silmaril.SSA.KrishnaswamiRunOrder.Conc.MetaLaw.Thms
import Silmaril.SSA.KrishnaswamiDesignations.Std.MetaAx.Thms

namespace SSA.LoopRetraction.Observation.Example
open SSA.Designated.SC.Std

example : RunOrder.Ref.CDer (specs ℕ).lift (eff ℕ) (ax ℕ)
    (.eqLab true (L ℕ) (immediate ℕ) ((h ℕ).ssubst (immediate ℕ)) (M ℕ)) :=
  (success (Sg := (specs ℕ).lift) (RunOrder.Ref.CLaw.substClosed ax_substClosed) true).eq.toCDer

example : Premises ℕ (RunOrder.Ref.CDerOn (specs ℕ).lift (eff ℕ) (ax ℕ) Rules) true ∧
    ¬ RunOrder.Ref.CDer (specs ℕ).lift (eff ℕ) (ax ℕ)
      (.eqLab true (L ℕ) (loop ℕ) ((h ℕ).ssubst (loop ℕ)) (M ℕ)) :=
  ⟨premisesRun true, no_equationRun true⟩

example : Designated.SC.CEqLab (RunOrder.SC.Std.poolEq ℕ) (L ℕ) (loop ℕ)
    ((h ℕ).ssubst (loop ℕ)) (M ℕ) := semantic

end SSA.LoopRetraction.Observation.Example
```

Save as `Client.lean` and run from the repository root.

```sh
m=Silmaril.SSA.LoopObservation.Thms
lake build --wfail +$m +Silmaril.SSA.KrishnaswamiRunOrder.Conc.MetaLaw.Thms +Silmaril.SSA.KrishnaswamiDesignations.Std.MetaAx.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean
lake env leanchecker --fresh $m
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 LoopObservation
```

## Worked derivation

Represent an entry with either of two tags. Enter by the first tag.
Project either tag to the same old entry. Only the body comparison
and the ordinary loop typings are inputs. This inner derivation
checks the three composites directly.

```lean
module
import Silmaril.SSA.LoopRetraction.Thms

namespace SSA.Lockset.Ref
open SSA.Designated.Ref hiding CDer
open SSA.Specified.Ref (OpSpecs)
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Interpretation A B W} {T : ThrModel I N}
  {Sg : OpSpecs T} {E : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m : S.LTy}
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m}
  {s : CTm T Γ ξ l (.lab k)} {t : CTm T Γ ξ (.prod k m) (.lab m)}
  {u : CTm T Γ ξ (.prod k (.prod m m)) (.lab (.prod m m))}

-- The new loop has two entry tags. Hide the tag by jumping to the same old entry.
example (ds : CDer Sg E Ax (.lab .part L s K))
    (dt : CDer Sg E Ax (.lab .part (.prod K M) t M))
    (du : CDer Sg E Ax (.lab .part (.prod K (.prod M M)) u (.prod M M)))
    (round : CDer Sg E Ax (.eqLab false (.prod K M)
      (u.ssubst (.pair (.fst .stoup) (.pair (.snd .stoup) (.snd .stoup))))
      (.pair t t) (.prod M M))) :
    CDer Sg E Ax (.eqLab false L (.fix s t) (.fst (.fix s u)) M) := by
  let h : CTm T Γ ξ (.prod m m) (.lab m) := .fst .stoup
  let π : CTm T Γ ξ m (.lab (.prod m m)) := .pair .stoup .stoup
  have dh : CDer Sg E Ax (.lab .part (.prod M M) h M) := .fst _ (.stoup _)
  have dp : CDer Sg E Ax (.lab .part M π (.prod M M)) := .pair _ (.stoup _) (.stoup _)
  have C : LoopRetraction.Composites Sg E Ax (fun _ _ => True) L M (.prod M M) h π
      (.fix s t) (.fix s u) :=
    ⟨(CDer.fst _ dp).toOn, (CDer.pair _ (.fix ds dt) (.fix ds dt)).toOn,
      (CDer.fst _ (.fix ds du)).toOn⟩
  exact (LoopRetraction.derive (LoopRetraction.Steps.all false) (.inl trivial)
    (.pair .stoup .stoup) ds.toOn dt.toOn du.toOn dh.toOn dp.toOn C
    (.andBeta1 trivial C.back (.stoup trivial .part)) round.toOn).toCDer

end SSA.Lockset.Ref
```

Save as `Client.lean`. From the repository root run

```sh
m=Silmaril.SSA.LoopRetraction.Thms
lake build --wfail +$m
lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean
lake env leanchecker --fresh $m
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 LoopRetraction
```

## Limits of the other two arguments

- **Case (a).** For an effectful conversion equal on runs to a
  map of entries, [`sim_map` and `sim_map_iff`](run-uniformity.md#a-conversion-equivalent-to-a-map)
  implement the argument. Here the sufficient name check is on
  the **old** invariant. An isolation test is exact under the
  stated safety, support and loop hypotheses.
- **Case (c).** [`LoopConversion.simulation` and `Store.delay`](loop-conversion.md)
  permit changes to the owned heap and prove the proposed deferral of
  private stores to exits. The conversion and both bodies are confined
  to actions preserving compatible frames, without fresh names or
  thread formers. The forward direction allows many results. One
  outcome of the terminating conversion, including its heap, suffices
  for the reverse. The broader conjecture allowing arbitrary bodies
  and the proposed connections to hiding and replacement remain open.

The note’s example of copying a heap counter to a parameter *while
continuing to write the cell* illustrates case (b). The client above
exercises the general rule with tags. It does not formalize that heap
program or assume unrestricted [outer soundness](../current.md#which-pool-equality).

[api]: ../../../../Silmaril/SSA/LoopRetraction/Thms.lean
[defs]: ../../../../Silmaril/SSA/LoopRetraction/Defs.lean
[typing]: ../../../../Silmaril/SSA/LoopObservation/Projection/Defs.lean
[typed-api]: ../../../../Silmaril/SSA/LoopObservation/Projection/Thms.lean
[ex]: ../../../../Silmaril/SSA/LoopObservation/Example/Defs.lean
[bound]: ../../../../Silmaril/SSA/LoopObservation/Thms.lean
[s4]: ../../../../Silmaril/SSA/KrishnaswamiStageOps/Conc/MetaThen/Thms.lean
[unif]: ../../../../Silmaril/SSA/KrishnaswamiPoolContexts/Thread/PoolUnifR/Thms.lean
