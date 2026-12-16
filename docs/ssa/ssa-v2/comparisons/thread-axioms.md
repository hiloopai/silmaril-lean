# Which SC thread axioms preserve deadlock?

**Neel Krishnaswami**, [*ssa-v2*][notice],
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`,
`notes/concurrent/refinement.md` §§4.3, 4.11–12 (O3, G4,
blob `041188afdbbe691886434d74f2f4a221e96da4f2`) and
`notes/concurrent/equations.md` §4.12.

**Fourteen of the fifteen thread and lock rules hold as stated.
Exchanging two acquisitions needs a restriction.** Both sides can
be valid at the same assertion and post, yet each can reach a joint
deadlock that the other misses.

The [public API][api] is in `SSA.Interpreted.Ref.ThreadAxioms`.
It acts on Krishnaswami's [actual region laws][claw] (`CLaw` at
`146c6de8f986ac823e6d6bff7aee3a5f86d5a283`). Each law has a theorem
of the same name. The original constructors and semantics are unchanged.

## Applying the rules

[`OnDomain x y P`][defs] quantifies over valuations, parts satisfying
`P` and finite sets containing the names of the valuation and part.
Where **both** denotations are supported and free of reachable local
faults, it proves both directions of the [five-observation order][order]
with the empty stop post. It does not establish these domain premises.

All rules use the nominal support law W1 and equivariance of the base
machine. The thread model supplies equivariance of formulas. The
first and past rules additionally use no invention of names and
locality of the base actions.

| Constructors | Side conditions and proof |
| --- | --- |
| `forkJoin`, `forkFork` | [Serialize or exchange][fork]. The term semantics gives the child-stop property for inlining and swaps the two bound variables for exchange. |
| `forkFirst`, `forkPast` | [Local and totally typed][local] child or parent prefix, respectively. First keeps the pure entailment in the rule. Past uses precision at an admissible fork to identify the parent frame for every split. |
| `joinJoin`, `detachJoin`, `detachDetach`, `detachNewlock`, `detachAcquire`, `detachRelease`, `detachDestroy`, `detachFork` | [Handle equations][handles]. Weaken the expression for the old handle under the fresh binder. Only the parent detaches. |
| `newlockDestroy`, `acquireRelease` | [Eliminate a private lock][order] or a [whole-lock round trip][locks]. The latter uses the original full-share assertion. |
| `acquireAcquire` | Added premise `SwapGuard`. At every part of the assertion the names coincide or the principal has a full unheld cell of either lock. `guard_of_full` recognizes a full cell with arbitrary frame. |

`classify` eliminates the original `CLaw … true` proof. It gives the
comparison, an unguarded swap, or the same law with thread rules
disabled. These alternatives can overlap. The last one leaves the
six inherited constructors (input axiom, two observation rules and
three read-only rules) to their own proofs. This is a theorem about
law instances. It does not assert soundness of all equality derivations
or change the syntax of the calculus.

With both partial typings, `typed` recovers Krishnaswami's
`SC.PoolEqAt` and both `Pool.ShowsStuckS` directions. For run triples
use [`RunOrder.on_valid`][runs] pointwise. The proofs adapt his
`SC/Conc/EqPoolGoals` and `SC/Thread/PoolLawGoals` for the region
denotations and call the independent five-observation tree theorems.
At `fb5e76f8692845715b9224d9b66eaf0c53d50ec4`, the fifteen rules
in `lean/SSA/Generic/Calculus/Conc/EqLaw.lean` agree with the public
constructors (the variable swap is named `swap9BA` here).
Krishnaswami's new `SC/Thread/PoolLeRLoop` addresses R3. These
proofs concern the separate thread-axiom question R7 in §4.13.

## Counterexample in the syntax

[`Halves.pre`][pre] requires two distinct lock names, half a share
of each and empty invariants. Both regions return unit after taking
both locks. Their common partial post allows any remaining resources.

[`Halves.law`][test] constructs the original unguarded axiom.
`Halves.valid` proves **both** partial typings and four-observation
equality at every admissible valuation and part.
`Halves.incomparable` gives one supported valuation (keys 0 and 1)
and part refuting each direction of the fifth clause. The [G4
observer][locks] can hold one lock and try to take the other.
The order affects whether the observer must move before deadlock.
This refutes unrestricted exchange. The guard is sufficient in
general and [sharp on the two-cell tests][locks].

## Reproduce

Save as `Client.lean` outside the library. The example applies the
unguarded source axiom and exhibits its semantic failure. The second
example applies the repaired rule using the standard lock assertion.

```sh
m=Silmaril.SSA.Refinement.ThreadAxioms.Halves.Thms
make check CHECK_TARGETS="+$m"
lake env lean -DwarningAsError=true Client.lean
lake env leanchecker --fresh "$m"
```

```lean
module
import Silmaril.SSA.Refinement.ThreadAxioms.Halves.Thms

namespace SSA.Interpreted.Ref
open _root_.SSA.Ref SC ThreadAxioms
open scoped Pointwise ProdAlg

example (𝓔 : CEffAlg (SC.Std.thr ℕ)) (Ax : CAx (SC.Std.thr ℕ))
    (Ty : CJudg (SC.Std.thr ℕ) 𝓔 → Prop) :
    CLaw 𝓔 Ax Ty true Halves.post Halves.left Halves.right Halves.pre ∧
      SC.CValidReg Halves.post Halves.left Halves.pre ∧
      SC.CValidReg Halves.post Halves.right Halves.pre ∧
      SC.PoolEqAt Halves.left Halves.right Halves.pre ∧
      ¬ OnDomain Halves.left Halves.right Halves.pre :=
  ⟨Halves.law 𝓔 Ax Ty, Halves.valid.1, Halves.valid.2.1, Halves.valid.2.2, Halves.fails⟩

example {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
    {S : Sig} {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}
    (he : I.mach.Equivariant) (hw : NomSepAlg.W1 𝔸 W)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
    (v w : Tm S .pure ξ.ctx (.base T.lck)) (R : FmlIn T Γ) (r : CTm T Γ ξ l .reg)
    (P : CAssn T Γ) (full : P.Entails ((lockA 1 one_pos (le_refl 1) v.lg R).star .top)) :
    OnDomain (.acquire v (.acquire w r)) (.acquire w (.acquire v r)) P :=
  acquireAcquire he hw v w r (guard_of_full v w R full)

#print axioms classify
#print axioms Halves.valid
#print axioms Halves.incomparable
end SSA.Interpreted.Ref
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/Refinement/ThreadAxioms/Thms.lean
[defs]: ../../../../Silmaril/SSA/Refinement/ThreadAxioms/Defs.lean
[claw]: ../../../../Silmaril/SSA/KrishnaswamiSyntax/Conc/EqLaw/Thms.lean
[pre]: ../../../../Silmaril/SSA/Refinement/ThreadAxioms/Halves/Defs.lean
[test]: ../../../../Silmaril/SSA/Refinement/ThreadAxioms/Halves/Thms.lean
[order]: no-fault.md
[fork]: thread-order.md
[local]: reorder.md
[handles]: handle-order.md
[locks]: open-lock.md
[runs]: run-order-d5ca7124.md
