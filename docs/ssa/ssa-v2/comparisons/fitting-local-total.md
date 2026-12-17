# Local totality at assertion members

**[Neel Krishnaswami][notice]**, *ssa-v2*, `notes/concurrent/total-runs.md`
§10.7 (P6) and `notes/concurrent/invariant-safety.md` §7.12, introduced
`TotClLocalEnds` at `aa55df56b101537cecd84b3411535fad12ca07fb`. At
`f103e7f4d8610c940e6caaf04c34d377ca9d05e1` he proved the fitting-start
repair, refuted the unrestricted tree claim with an empty lock invariant
and described the region argument informally.

**The unrestricted premise also fails for an actual local region.** The
[program][defs] and [proofs][api] below are independent additions. They
use an inhabited, precise lock invariant and a precondition that admits
fitting inputs. Neel's repaired fork laws and standard soundness retain
their original scope.

## One child with two tags

Use the [standard heap assertion][starts] owning address `a` and a whole
unheld lock protecting address `b`. Add the level and lockset obligation
required of a fork-first child. Use the same resource formula on return.
The pure guard `a = b ∨ tag = right` restricts only the left branch.

| Admitted input | Fitting pool | Program |
| --- | --- | --- |
| Left, `a = b` | Impossible | Take the recursive back edge forever |
| Right, `a ≠ b` | Exists | Return unit |
| Right, `a = b` | Impossible | Return unit |

When the addresses coincide, the lock table and the thread would have
to own the same cell. At such a part every supported tree refines the
supported unit return on runs. That return preserves the resources and
obligation, so hereditary validity descends to the program. The left
branch denotes bottom. Unfolding any original total triple at bottom
gives a contradiction, even with freely chosen posts, levels and lockset.
At every admitted input with a fitting start, `Counter.left_no_start`
rules out the left tag and `Counter.den_right` gives the child denotation
`Tree.ret ()`. This says nothing about termination of other threads.

## Exact criterion

Suppose the base machine is equivariant and the state satisfies the support
law W1. Then `all_start_of_ends` shows that unrestricted local ends imply
`∀ p, Pool.HasStart I.sig Unit T.sem ∅ p`. Here ∅ is a lower bound on the
reservation. A start includes enough names to support the actual input.

The return-versus-bottom test and equivariance of the order make absence of
a start an equivariant predicate on parts. Use this predicate as the
precondition of a closed unit loop with unrestricted post. Every admitted
part makes the loop hereditarily valid by comparison to a return. Any such
part would contradict the unrestricted premise at bottom. This argument
uses arbitrary semantic assertions. The heap example above uses only the
usual formula and assertion constructors.

Assume further that base actions invent no names, are local, and never
return a successful empty result set. Then Krishnaswami's
`scTotCl_local_endsS` gives the converse. Starts can grow their reservation
and change result type. Hence the unit-result test at ∅ suffices.
`totClLocalEnds_iff` combines both directions.

## Proof index

Names are under `SSA.FittingEnds`. The historical premise and endpoint
test are `SSA.Vaa55df56.Ref.TotClLocalEnds` and `CTotEnds`.
The [repaired test][repair] is `SSA.Vf103e7f4.Ref.CTotEndsS`.

| Question | Lean evidence |
| --- | --- |
| Does the counterexample meet the semantic total premise of fork-first? | `Counter.isLocal`, `Counter.pure_guard`, `Counter.typed` at the full unit effect |
| Can the input fit? | `Counter.fitting_input` gives genuine starts. `Counter.failure` gives a supported entry excluding every original total triple. |
| Is the unrestricted premise true on the standard heap? | `Counter.not_totEnds`, `Counter.not_totClLocalEnds` refute it for every infinite name type with decidable equality. |
| Does the child satisfy the repaired premise? | `Counter.endsS` applies Krishnaswami’s theorem to the same region and assertion. |
| Is the example derivably total? | `Standard.ends_of_derivation`, `Counter.not_derived` use earlier standard soundness for the selected rules. |

The derivability results concern `SSA.Va743ddf4.Ref.CDerOn` with the
standard specifications, effects and axioms. They assume
`∀ b, R b .fixUnif → (poolEqRuns A).Unif`. The original total typing
induction gives `CTotEnds` even without locality. The unrestricted
premise ranges over all hereditarily valid local regions. Its refutation
needs no uniformity hypothesis. Both `CTotEnds` and `CTotEndsS` allow
existential posts. `Counter.valid` separately proves the specified
hereditary return contract.

## Public import

Run `make check CHECK_TARGETS=+Silmaril.SSA.FittingLocalTotal.Thms`.
Save the following as `Client.lean` and run `lake env lean Client.lean`.

```lean
module
import Silmaril.SSA.FittingLocalTotal.Thms

open SSA SSA.Designated.SC.Std SSA.FittingEnds
open scoped ProdAlg

example : ¬ Vaa55df56.Ref.TotClLocalEnds (thr ℕ) := Counter.not_totClLocalEnds

example : Vf103e7f4.Ref.CTotEndsS (Counter.term (A := ℕ)) Counter.pre ∧
    ¬ Vaa55df56.Ref.CTotEnds (Counter.term (A := ℕ)) Counter.pre :=
  ⟨Counter.endsS, Counter.not_totEnds⟩

example : ∃ q ∈ (Counter.pre (A := ℕ)).sat (((((), (2 : ℕ)), (1 : ℕ)), (0 : ℕ)), .inr ()),
    ∀ D : Finset ℕ, Pool.HasStart (model ℕ).sig Unit (thr ℕ).sem D q.1 :=
  Counter.fitting_input 0 1 2 (by decide)
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[defs]: ../../../../Silmaril/SSA/FittingLocalTotal/Defs.lean
[api]: ../../../../Silmaril/SSA/FittingLocalTotal/Thms.lean
[starts]: fitting-effect-starts.md
[repair]: ../../../../Silmaril/SSA/KrishnaswamiLocalEnds/Thms.lean
