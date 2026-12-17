# Loop uniformity on the standard SC heap

**Neel Krishnaswami**, [*ssa-v2*][notice], `notes/concurrent/equations.md`
§4.6 and `notes/concurrent/refinement.md` §§4.3, 4.12–4.13 at
`2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. The
[designated calculus][rules], [standard heap axioms][axioms] and
[general uniformity obligation][field] are his. The results below
are independent extensions of the [designated release][release].

**A source variant makes the outer rule derivable.** Local bodies
also admit name loss under the token condition below, even in an
infinite loop. Only the forward test for infinitely marked runs remains
open on this heap. The [counterexample on a different SC machine][negative]
has no inner proof of its premise.

[Hidden names and infinite paths](uniform-reserve.md) extends these
results to two threaded fragments without a variant. It includes a
loop that forgets a freshly joined thread ID at every backedge.

## The question and its quantifiers

Let `t` and `t'` be the source and target bodies, `s` the common exit,
and `h` the pure map of source entries to target entries. The
[square][square] compares one source round followed by mapping just
the backedge with first mapping the input and then running one target
round. The conclusion compares the two feedback terms including `s`.
An equation holds at **every** value environment, entry, satisfying
part with its obligation, and finite name set containing the names of
the environment, entry and part.

[Theorems on finite and infinite runs][tests] apply to that actual
label equation. Moving `s` into each body by naturality allows the
[existing tree theorems][tree] to compare the two complete terms.
Write `u` for the original loop and `v` for the mapped loop.

| Observation in the released order | From `u` to `v` | From `v` to `u` |
| --- | --- | --- |
| Complete finite pool and observer endpoint (`Ends`) | Proved | Proved |
| Reachable observer state (`Covers`) | Proved | Proved |
| Autonomous divergence at a given observer endpoint (`DivAt`) | [Proved](uniform-swap.md) | Proved |
| One path with infinitely many marked moves (`Infs`) | Open in general | Proved |

`feedback_partial` proves both finite tests and the full reverse order.
`feedback_iff_infinite` reduces equality to the two forward infinite tests.
On the standard heap, [`Std.fixUnif_divAt`](uniform-swap.md) settles
divergence. `Std.fixUnif_failure_iff` characterizes the remaining
obstruction by two source inputs differing by one private swap.
`Std.fixUnif_iff_of_der` takes all four typings from the fixed standard
calculus and the **outer** square from the same calculus with only
unrestricted outer `fixUnif` excluded. A separate finite witness for
each checkpoint cannot establish `Infs`. Joint deadlock is a fifth
observation in R0, outside this equivalence.

## Ways to discharge the rule

The generic namespace is `SSA.Designated.Ref.UniformDer`. Here
`Std` abbreviates [`SSA.Designated.SC.Std`][std].

| Premise | Result |
| --- | --- |
| A well-founded equivariant source variant `V` with invariant `V.ex` | [`unfolding`, `feedback_variant`][variant] work for any designated SC equality. The square makes the mapped loop a solution of the source unfolding. Partial typing with `V.lower` on the backedge gives uniqueness. Neither purity of the map nor termination of each body is needed. `Std.fixUnif_variant_of_der` allows all typing rules. |
| The variant and a proof of the square | [`derive_feedback`][syntax] constructs a **proof tree** using stoup substitution, beta, congruence and `fixUnique`. [`Rules`][fragment] excludes only unrestricted outer `fixUnif`. For S4 the typings of `t`, `t'`, and `h` also exclude `roInv`. The axioms must be closed under substitution, as witnessed by `Std.ax_substClosed`. `Std.sound_rules` interprets the result. |
| Both bodies local and `AdmitsEmpty M` | [`reflect_square`][local] and `Std.fixUnif_local` recover equality at the type. Every admitted base heap at an entry must also occur there with empty thread/lock tokens, possibly under another obligation. [Bisimulation][base] recovers the entire base tree. P9 compares it at empty tokens, then the typed comparison reinstates the actual tokens and postcondition. The exit can use threads. |
| An inner proof of the square | `Std.fixUnif_of_inner` allows all inner rules and arbitrary thread nodes. [`reflag_inner`][flag] converts an outer proof without outer `law` steps into an inner proof with the same specifications, effects and axioms. `Std.sound_without_outer_law` even allows nested unrestricted uniformity. |

`Std.pool_and_runs_of_teq` gives both the pool equation and five-test
R0 in both directions for the typed results. The variant proof with
a pool square only establishes the four-test pool equation.

## Does the history example give a syntactic refutation?

[`SSA.Refinement.UniformDer`][premise] tests exactly the closed
projected round from the [history machine][negative]. If the equation
held at its type, typed uniformity followed by P7 would equate the
separated feedbacks. Thus `inner_separation` holds. By T2,
`not_derivable_inner` excludes any inner proof with valid specifications
and action effects and any fixed axioms sound at the type on valid
endpoints. `noExtra_inner` keeps all built-in rules and adds no region
axioms. `not_derivable_without_outer_law` excludes outer proofs with
the indicated restriction. Derivability with outer thread laws remains
open. The example's allocation chooses arbitrary ranks and stores
links in a history. These are outside the standard heap signature.

## Reproduce

[Two rounds][two] uses a two-element variant. The first label forgets
a location and jumps back, the second exits. [Silent feedback][spin]
instead repeats forever. Both examples violate `KeepsNames` on the
empty heap and derive their squares with the fixed standard axioms.
Neither example reads or writes a cell.

Save the client as `Client.lean` in a temporary directory. From the
project root, set `d` to that directory's absolute path.

```sh
p=Silmaril.SSA.Refinement.UniformDer
make check CHECK_TARGETS="+$p.Two.Thms +$p.Example.Thms +$p.Premise.Thms"
lake env lean -R "$d" -DwarningAsError=true -o "$d/Client.olean" "$d/Client.lean"
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" leanchecker --fresh Client' sh "$d"
```

```lean
module
import Silmaril.SSA.Refinement.UniformDer.Two.Thms
import Silmaril.SSA.Refinement.UniformDer.Example.Thms
import Silmaril.SSA.Refinement.UniformDer.Premise.Thms

namespace SSA.Designated.SC.Std
open _root_.SSA.Designated.Ref
open ForgetLocation (K)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace TwoRounds
example : Fixed (.eqLab true (.prod K dst) left right src) := squareDer
example : Fixed (.eqLab true K loopL loopR src) := loopDer
example : CEqLab (poolEq ℕ) K loopL loopR src ∧ ¬ erase.KeepsNames src :=
  ⟨poolLoop, losesName⟩
example (x : ℕ) : loopR.den () (.inl x) = Tree.ret () := (returns x).2
end TwoRounds

namespace ForgetLocation
example (b : Bool) : Der (.eqLab b (.prod K K) left right M) := squareDer b
example : CEqLab (poolEq ℕ) K loopL loopR M :=
  (pool_and_runs_of_teq typedLoop).1
example (x : ℕ) : loopL.den () x = ⊥ ∧ loopR.den () x = ⊥ := divergent x
end ForgetLocation
end SSA.Designated.SC.Std

namespace SSA.Refinement.UniformDer
open Uniform
open Nom Pool
open scoped PoolTraces.Uniformity
example {Sg : Designated.Ref.Specs model.toInterpretation} {E : Designated.Ref.CEffAlg thr}
    (hs : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (he : E.ActValid) :
    ¬ Designated.Ref.CDer Sg E noExtra (premise.judg false) :=
  fun d => noExtra_inner hs he d.toOn
end SSA.Refinement.UniformDer
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[release]: ../krishnaswami-designations.md
[negative]: outer-uniformity.md
[rules]: ../../../../Silmaril/SSA/KrishnaswamiDesignations/Conc/Rules/Thms.lean#L565
[axioms]: ../../../../Silmaril/SSA/KrishnaswamiDesignations/Std/AxAgree/Defs.lean#L34
[field]: ../../../../Silmaril/SSA/KrishnaswamiDesignations/Conc/EqUnif/Defs.lean
[tree]: ../../../../Silmaril/SSA/PoolTraces/Comparison/Revised/Thms.lean
[square]: ../../../../Silmaril/SSA/Refinement/UniformDer/Local/Defs.lean
[std]: ../../../../Silmaril/SSA/Refinement/UniformDer/Standard/Thms.lean
[tests]: ../../../../Silmaril/SSA/Refinement/UniformDer/Finite/Thms.lean
[variant]: ../../../../Silmaril/SSA/Refinement/UniformDer/Variant/Thms.lean
[syntax]: ../../../../Silmaril/SSA/Refinement/UniformDer/Syntax/Thms.lean
[fragment]: ../../../../Silmaril/SSA/Refinement/UniformDer/Syntax/Defs.lean
[local]: ../../../../Silmaril/SSA/Refinement/UniformDer/Local/Thms.lean
[base]: ../../../../Silmaril/SSA/Refinement/UniformDer/Base/Thms.lean
[flag]: ../../../../Silmaril/SSA/Refinement/UniformDer/Reflag/Thms.lean
[premise]: ../../../../Silmaril/SSA/Refinement/UniformDer/Premise/Thms.lean
[two]: ../../../../Silmaril/SSA/Refinement/UniformDer/Two/Thms.lean
[spin]: ../../../../Silmaril/SSA/Refinement/UniformDer/Example/Thms.lean
