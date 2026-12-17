# How long may an SC loop wait for the next observation?

**The standard-heap outer equation holds exactly when it transfers
delay bounds on finite tests.** For one named schedule, choose a bound
for each successive mark *before* choosing how many marks to test.
The proofs of the finite tests may choose unrelated fresh names,
threads and transitions. Lean constructs one run with infinitely many
marks. The [fixed syntactic axioms](ranked-derivations.md) always transfer
such bounds. [Marked checkpoints](mark-uniformity.md) prove the
equation for joined source bodies and a wider class with live children.

**Neel Krishnaswami**, [*ssa-v2*][credit], `notes/concurrent/equations.md`
§4.6, `refinement.md` §4.14 and `ghost.md`, “`fix-unif` and `fix-sim` on
the order on runs”, at `aec6fb553e800aebde68380dab7b86ef6da49fba`.
The [revised calculus][run] uses mutual run refinement and omits the
law exchanging two acquisitions. These changes date to
`34bc3cf80b02eafb96fb7b0a80c29d796183b95d`. The results here extend
Krishnaswami’s pool, cutoff and soundness proofs. The equation cases
of the [induction][other] adapt his `lean/SSA/SC/Conc/Sound.lean`.
The [earlier results][swap] and both law tables are unchanged.

## What is proved for the actual rules?

The namespace is `SSA.RunOrder.SC.Std`. Fix any infinite atom type
with decidable equality. Use the standard specifications, effects and
heap axioms. Write `u = fix s t`, `v = h.ssubst (fix s t')`. The
premise runs `t` then maps the backedge by the pure `h`, or maps
the input then runs `t'`. The exit `s` is shared and can have effects.

| Question | Public theorem and scope |
| --- | --- |
| Does every derivation, including nested outer uniformity, hold? | [`sound_iff_budgets`][der] answers this for **any** rule set `R`. It is equivalent to [`Transfers M u v`][tests] for every [`OuterSquare A R`][instance]. The record requires that `R` enable outer `fixUnif` and derive the four typings and square. It assumes no semantic equation. |
| Where could full soundness fail? | [`unsound_iff_delay`][der] gives an enabled square with a **derivable and semantically true** premise and the single-schedule obstruction below. Conversely such a witness refutes soundness. The proof inducts on the released derivations. It uses the induction hypothesis for the premise and unconditional inner soundness for the false flag. |
| What about just one application? | [`fixUnif_iff_budgets`, `fixUnif_failure_iff_delay`, `fixUnif_of_internalAcc`][one] take four unrestricted partial typings. Only the square’s proof excludes unrestricted outer `fixUnif`. Internal accessibility of the target from every reachable state suffices. This permits bottom, infinitely many external moves and loss of names. It tests the whole pool, including spawned threads. |
| Which inclusions already hold? | Using [run determinacy][det], [`sound_of_no_fixUnif`, `fixUnif_histories`, `fixUnif_iff_pool`][std] and [`feedback_stuck`][typed] yield both directions of termination, coverage, divergence at each observer endpoint and possible joint deadlock, plus reverse marked inclusion. Only forward marked inclusion needs the delay test. |
| Does changing the law table matter? | [The single-application theorems][one] also have separate `SSA.Designated.SC.Std` versions for the historical square and four tests. [`stuck_forward`][dead] needs the forward **run** square. Its cutoff proof uses no name guard. The equivalence of the two loop observations at a revised square gives no general equivalence between the two law tables. |

## The schedule test

Use any admitted input, parameter environment, part and obligation,
any supported, fitting one-thread start, and any named observer. Take
a [word tester][tester] with an initial list of letters followed by a
stream of blocks, each beginning with a mark. A letter includes both
observer states, its label, made and learned names, and the mark.
`Read` allows renamings fixing the initial known set.

* [`Prefix U b 0 n a`][budget] asks for a finite path from `a`.
  Before required mark number `i` (counting from zero), allow up to
  `b i` transitions since the previous required mark. Additional
  marks in the gap are permitted.
* [`many_iff`][compact] identifies arbitrary finite feasibility with
  `∀ n, ∃ b, Prefix U b 0 n a`. [`trace_iff`][trace] identifies
  `Infs` on a supported good pool in the tester with
  `∃ b, ∀ n, Prefix U b 0 n a`. `Transfers` requires a target
  budget whenever the source has one, on the **same** tester. The
  target budget may be larger at every position.
* [`finite_renamings`, `read_finite`, `trace_reps`][trace] explain
  why fresh names cause no further compactness condition. On a finite
  support record which atoms map into the currently known set, and
  where. Equal records can be aligned by a permutation fixing that
  set. The successor pool is determined by the observer label.
  Together with [standard internal branching][choices], this gives
  finitely many legal successor representatives at each reachable
  state. The original observer may branch arbitrarily.
* [`inf_iff_bounded`][compact] repeatedly chooses a successor still
  admitting arbitrarily long demands. The current gap budget decreases
  until a real mark occurs. [Completeness of the word tests][words]
  returns an actual observer run. No infinite reserve or global
  permutation is assumed.

**Failure has a specific shape.** [`DelayFailure`][tests] fixes one
input `x`, swaps one atom private to `x` for a fresh atom, and admits
both inputs at the same part and obligation. Both atoms are known at
the common start and both inputs map to the same value. On one word,
`u(x)` has a uniform budget. Each of `u(swapped x)` and `v(x)` meets
every finite demand but fails every uniform budget. In **each** pool,
[`trace_stall`][stall] exhibits a reachable infinite sequence of actual
internal steps. Every state on that sequence retains all finite demands.
After any future marked move from that region, the remaining number
of marks is bounded. The bound can depend on the move and its history.

This criterion still quantifies over infinite schedules and functions
`ℕ → ℕ`. It gives no decision algorithm or computable bound. The
proof includes `flip`. Removing it leaves scheduler choices. The
[finitely branching counter][counter] shows why even deterministic
internal steps and deterministic marked moves can lose the uniform
bound when interleaved. It is a separate transition system and
supplies **no** typed standard-heap counterexample. A square known
only to be semantically true on runs may lack a derivation. Unrestricted
uniformity from that premise alone remains open.

## A conversion equivalent to a map

For case 4(a) of the ghost note, [`Represents`][rep] requires safety
and equivalence on runs of `h a` to returning `τ a` at each invariant
part. [`round_map` and `initial_map`][map] replace the conversion in
the premise and before feedback. With Krishnaswami’s round safety,
support and invariant hypotheses, [`sim_map`][map] proves the equation
for a name-preserving map. [`sim_map_iff`][map] replaces that sufficient
guard by the exact [source isolation test][isolation] for both infinite
observations. These results allow a syntactically effectful conversion.
A result depending on the part or a silent change of the part in
case 4(c) requires a different argument.

## Reproduce

The client checks the revised rule restriction and the consequence
of deriving the forbidden two-lock exchange even with all rules.
It also exercises the historical [changing-ID loop][fresh] and the
counter’s quantifier order. Save the Lean block as `Client.lean` in
a temporary directory `d` with an absolute path. Run from the root.

```sh
p=Silmaril.SSA.Refinement.RunUniformity
make check CHECK_TARGETS="+$p.Derivation.Thms +$p.Map.Thms +$p.Counter.Thms +Silmaril.SSA.Refinement.UniformReserve.Fresh.Thms +Silmaril.SSA.KrishnaswamiRunOrder.Compatibility.Standard.Thms"
lake env lean -R "$d" -DautoImplicit=false -DwarningAsError=true -o "$d/Client.olean" "$d/Client.lean"
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" leanchecker --fresh Client' sh "$d"
```

```lean
module
import Silmaril.SSA.Refinement.RunUniformity.Derivation.Thms
import Silmaril.SSA.Refinement.RunUniformity.Map.Thms
import Silmaril.SSA.Refinement.RunUniformity.Counter.Thms
import Silmaril.SSA.Refinement.UniformReserve.Fresh.Thms
import Silmaril.SSA.KrishnaswamiRunOrder.Compatibility.Standard.Thms

namespace SSA.RunOrder.SC.Std
open Designated.SC.Std (specs eff ax)
open Designated.Ref.UniformDer (Rules)
open Designated.Ref.RunUniformity
open Designated.Ref.PoolSwitch.TwoLocks (post left right pre fails)
open scoped ProdAlg

example : Sound ℕ Rules := by
  apply sound_iff_budgets.mpr
  intro x
  have := x.enabled
  simp [Rules] at this

example (d : RunOrder.Ref.CDer (specs ℕ).lift (eff ℕ) (ax ℕ) (.eqReg true post left right pre)) :
    ∃ x : OuterSquare ℕ (fun _ _ => True),
      Designated.Ref.UniformDer.Square (poolEq ℕ) x.K x.M x.M' x.t x.t' x.h ∧
      DelayFailure x.M (.fix x.s x.t) (x.h.ssubst (.fix x.s x.t')) x.h := by
  apply unsound_iff_delay.mp
  intro sound
  exact fails (ceqReg_poolEq_iff.mp (sound _ d.toOn)).2.2

end SSA.RunOrder.SC.Std

namespace SSA.Designated.SC.Std.UniformReserve.Fresh
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.RunUniformity
open scoped ProdAlg

example : Transfers M loopL loopR := by
  have dh : CDer (specs ℕ) (eff ℕ) (ax ℕ) (.lab .part K erase M) := by
    refine CDer.lam (𝓔 := eff ℕ) (ε := Fx.none) .part ?_
    exact .app .part (.stoup .part) .unit (Fx.le_refl _)
  exact (fixUnif_iff_budgets (s := ForgetLocation.exit) (t := source) (t' := target)
    (.lam (.app .unit .stoup)) (.stoup .part) step.toCDer (.snd .part (.stoup .part)) dh square).mp poolLoop

end SSA.Designated.SC.Std.UniformReserve.Fresh

open SSA.Sys.MarkBudget

example : (∀ n, ∃ b, Prefix counter b 0 n (.inl 0)) ∧
    ¬ (∃ b, ∀ n, Prefix counter b 0 n (.inl 0)) :=
  ⟨many_iff.mp counter_separates.1, counter_separates.2.1⟩
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[run]: ../krishnaswami-run-order.md
[swap]: uniform-swap.md
[other]: ../../../../Silmaril/Proofs/SSA/Refinement/RunUniformity/Other.lean
[der]: ../../../../Silmaril/SSA/Refinement/RunUniformity/Derivation/Thms.lean
[instance]: ../../../../Silmaril/SSA/Refinement/RunUniformity/Derivation/Defs.lean
[tests]: ../../../../Silmaril/SSA/Refinement/RunUniformity/Delay/Defs.lean
[one]: ../../../../Silmaril/SSA/Refinement/RunUniformity/Comparison/Thms.lean
[std]: ../../../../Silmaril/SSA/Refinement/RunUniformity/Standard/Thms.lean
[typed]: ../../../../Silmaril/SSA/Refinement/RunUniformity/Typed/Thms.lean
[dead]: ../../../../Silmaril/SSA/Refinement/RunUniformity/Stuck/Thms.lean
[tester]: ../../../../Silmaril/SSA/PoolTraces/Defs.lean
[budget]: ../../../../Silmaril/SSA/Refinement/RunUniformity/Budget/Defs.lean
[compact]: ../../../../Silmaril/SSA/Refinement/RunUniformity/Budget/Thms.lean
[trace]: ../../../../Silmaril/SSA/Refinement/RunUniformity/Traces/Thms.lean
[choices]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Choices/Thms.lean
[words]: ../../../../Silmaril/SSA/PoolTraces/Thms.lean
[stall]: ../../../../Silmaril/SSA/Refinement/RunUniformity/Stall/Thms.lean
[counter]: ../../../../Silmaril/SSA/Refinement/RunUniformity/Counter/Thms.lean
[rep]: ../../../../Silmaril/SSA/Refinement/RunUniformity/Map/Defs.lean
[map]: ../../../../Silmaril/SSA/Refinement/RunUniformity/Map/Thms.lean
[isolation]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Entry/Defs.lean
[fresh]: ../../../../Silmaril/SSA/Refinement/UniformReserve/Fresh/Thms.lean
[det]: run-determinacy.md
