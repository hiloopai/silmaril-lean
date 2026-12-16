# Soundness of guarded SC equations

**Neel Krishnaswami**, [*ssa-v2*][notice],
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`,
`notes/concurrent/refinement.md` §§4.3–4.5, 4.11–4.12 (O3, G4)
and `notes/concurrent/equations.md` §4. The [interpreted calculus][syntax]
is his release at `146c6de8f986ac823e6d6bff7aee3a5f86d5a283`.
The [order on runs][r0] is his R0 at `1df3cb17934d33043540b19d20eeca6dc938c1b3`.

**Every guarded derivation preserves all five observations.**
Unrestricted soundness is false even for the standard SC heap with
its own specifications, effects and input axioms. The repair changes
no released rules. Its namespace is `SSA.Interpreted.Ref.Guarded`.
The guard here concerns exchanging acquisitions. Krishnaswami’s
[later observation policy][observe] belongs to a separate calculus.

## What the theorem gives

[Equation.region and Equation.label][thms] give both partial typings
and mutual [no-fault refinement][order]. At **every** valuation and
part satisfying the precondition, start with any finite knowledge
covering their names. Labels also quantify over the entry value and its
names. For every admissible observer and fitting start, each side
matches the other’s final outcomes, observer reachability, autonomous
divergence, infinite marked interaction and joint deadlock at the same
observer endpoint. The hidden states need not coincide.

[Equation.region_runs and Equation.label_runs][runs] give
`SSA.Pool.EquivRet` directly. For a monotone stop post, `rel_iff`
identifies the underlying tree comparison with `Pool.EquivR` **on
two trees safe for the stated posts**. With a monotone return post,
`Rel.runs` also gives both run triples at that post. Equations use a
return post that records known names and the empty principal stop post.
This does not identify tree safety with run validity.

## Which derivations qualify?

[Der][der] reuses Krishnaswami’s `CDer` at flag `false` and his
one-step relation `CStep` for outer equations. In `Der.next`, every
proposed premise must have a smaller derivation. `Equation.original`
maps back to a derivation of the very same equation at flag `true`.
`base_iff` keeps all original typings and inner equations.

| Source rules | Proof and conditions |
| --- | --- |
| Input `ax` | [TypedInput][inputs] asks only for segment equality at the type for valid instances of the supplied axiom family. [Standard.inputs][std] proves this for the heap axioms. |
| `observe`, `observeDiscard` | [Equation.inherited][thms] retains the original witness, functionality and entailment conditions where required. Discarding an unused witness needs only the typings. |
| `discard`, `duplicate`, `commuteRo` | Read-only effect and unit exit effect as in `CLaw`. Discard requires total typing. Duplication and commutation require partial typing. All six inherited cases follow from Krishnaswami’s `sat_ofTEq_inner` and [P7 with deadlock][p7]. |
| Fifteen thread and lock laws | [Equation.law][thms] uses both original partial typings and [the law classification][axioms]. `forkFirst` requires the local child’s total typing and pure entailment. `forkPast` requires the local parent prefix’s total typing on its frame. [swap_iff][laws] restricts exchange to coincident names or a whole unheld share of either lock at each input. |
| Equivalence, structural rules and congruence | [Der.step][thms] takes the original rule with repaired premises. The [concrete equality semantics][model] keeps both safety proofs through sequencing, both fork branches, framing and forgetting names. No fair scheduling or global termination premise. |
| Iteration | `Equation.fix` changes both the exit and the body at a common invariant. The body can fork. The original beta, naturality, diagonal and well-founded uniqueness rules remain. `fixUnifN` permits state maps that retain the invariant state’s names in the image, part or support of the bodies. |

[Conditions][inputs] requires W1, equivariance, no invention, local
base actions and I0. I0 excludes an empty successful response set for
an interpreted base action. Faults and blocking on locks or joins
remain possible. [Inputs][der] also requires valid specifications
including freshness and valid action effects. [Standard.sound][std]
discharges all these hypotheses.

The [context proofs][contexts] supply sequencing and iteration.
The adaptations of Krishnaswami’s `SC/Conc/EqPool`, `Sound`,
`EqPoolNoEff` and `SC/Thread/PoolUnifEq` assemble them into an
equality semantics and a proof by induction. The guarded derivation,
soundness for it and the separation below are Silmaril additions.
[Mixed typing][mixed] concerns safety of a program in a different
interpretation.

## Boundaries

- At the outer flag, `Allowed` excludes `det` and unrestricted
  `fixUnif`. The [determinacy extension](outer-equations.md) proves
  the original outer `det` step and admits it throughout guarded proofs.
  Both are available in the full inner calculus via `Der.inner`.
- `eqEffectReg` and `eqEffectLab` keep their original **inner**
  equation premise. [Standard.noEffectTransfer][std] refutes
  `KeepsEffAt` for each outer effect predicate. Taking and releasing
  a whole lock matches return in all five observations, but an
  acquire node fails the predicate test.
- [Exchange.unguarded][test] derives the original swap at **two half
  shares**, with the obligation token needed to type both orders.
  `incomparable` refutes both directions of R0 at one admissible input.
  `rejected` excludes *any* repaired derivation of this equation.
  `guarded` derives the same swap when only the first share is whole.
  `inhabited` witnesses both preconditions on keys 0 and 1.

## Reproduce

Save the client below outside the library and run from the project root.

```sh
m=Silmaril.SSA.Refinement.Guarded.Exchange.Thms
make check CHECK_TARGETS="+$m"
lake env lean -DwarningAsError=true Client.lean
lake env leanchecker --fresh "$m"
```

```lean
module
import Silmaril.SSA.Refinement.Guarded.Exchange.Thms

namespace SSA.Interpreted.Ref
open _root_.SSA.Ref _root_.SSA.Interpreted.SC _root_.SSA.Interpreted.Ref.Guarded
open _root_.SSA.Std (sigD16)
open SC.Std (thr specs eff ax)
open scoped Pointwise ProdAlg

example : CEq (specs ℕ) (eff ℕ) (ax ℕ) true Exchange.halves ∧
    ¬ Equation (specs ℕ) (eff ℕ) (ax ℕ) Exchange.halves :=
  ⟨Exchange.unguarded, Exchange.rejected⟩

example : Exchange.full.Holds ((Standard.conditions ℕ).outer (thr ℕ)) :=
  Standard.sound ℕ Exchange.guarded

-- Exchange two acquisitions in a loop body. The continuation can exit
-- or restart. A separate derivation may change the loop's exit handler.
example {Γ : Ctx sigD16} {ξ : Comp Γ} {A : sigD16.Ty} {l k : sigD16.LTy}
    {L : LTyR (thr ℕ).parts Γ l} {K : LTyR (thr ℕ).parts Γ k}
    {P : CAssn (thr ℕ) (A :: Γ)} {φ : Fx}
    {s s' : CTm (thr ℕ) Γ ξ l (.lab k)}
    (ex : Equation (specs ℕ) (eff ℕ) (ax ℕ) (.lab L s s' K))
    (v w : Tm sigD16 .pure (A :: ξ.ctx) (.base .lck))
    (r : CTm (thr ℕ) (A :: Γ) ξ.c (.prod k (.arr A)) .reg)
    (g : ThreadAxioms.SwapGuard (ξ := ξ.c) v w P)
    {ε ε' : (eff ℕ).E (A :: Γ)}
    (d : CDer (specs ℕ) (eff ℕ) (ax ℕ)
      (.reg .part (K.prod (.arr A P φ)).wk (.acquire v (.acquire w r)) P ε))
    (d' : CDer (specs ℕ) (eff ℕ) (ax ℕ)
      (.reg .part (K.prod (.arr A P φ)).wk (.acquire w (.acquire v r)) P ε')) :
    SC.CEqLab ((Standard.conditions ℕ).outer (thr ℕ)) L
      (.fix s (.lam (.acquire v (.acquire w r))))
      (.fix s' (.lam (.acquire w (.acquire v r)))) (.arr A P φ) := by
  have pair := Equation.swap v w r g d d'
  have body := Der.step (.congLam φ pair) ⟨rfl, by decide, by decide, fun e => nomatch e⟩
  exact Standard.sound ℕ (Equation.fix ex body)

#print axioms Equation.region
#print axioms Equation.region_runs
#print axioms Equation.label
#print axioms Standard.noEffectTransfer
#print axioms Exchange.rejected
end SSA.Interpreted.Ref
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[syntax]: ../krishnaswami-syntax.md
[r0]: ../../../../Silmaril/SSA/KrishnaswamiRunSafety/Thread/PoolLeR/Defs.lean
[observe]: ../krishnaswami-guarded.md
[der]: ../../../../Silmaril/SSA/Refinement/Guarded/Defs.lean
[thms]: ../../../../Silmaril/SSA/Refinement/Guarded/Thms.lean
[model]: ../../../../Silmaril/SSA/Refinement/Guarded/Model/Thms.lean
[inputs]: ../../../../Silmaril/SSA/Refinement/Guarded/Laws/Defs.lean
[laws]: ../../../../Silmaril/SSA/Refinement/Guarded/Laws/Thms.lean
[std]: ../../../../Silmaril/SSA/Refinement/Guarded/Standard/Thms.lean
[runs]: ../../../../Silmaril/SSA/Refinement/Guarded/Runs/Thms.lean
[test]: ../../../../Silmaril/SSA/Refinement/Guarded/Exchange/Thms.lean
[order]: no-fault.md
[contexts]: context-order.md
[axioms]: thread-axioms.md
[p7]: typed-endpoints.md
[mixed]: mixed-derivations.md
