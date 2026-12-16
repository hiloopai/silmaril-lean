# Derived rules for λ_lab with assertions

**Neel Krishnaswami** defines the calculus and states the rules in *ssa-v2*,
revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [source and attribution notice](../../../NOTICES/KrishnaswamiSSA/README.md).
These are new Silmaril derivations in his original 123-rule `SSA.Ref.Der`.
They extend [RuleCorrespondence](../RuleCorrespondence/Thms.lean).
All declarations below are in `SSA.BaseRuleRepair`.

## Simulation with a variant

Compare `notes/lab-assertions-theory.md` §1.9, `notes/lab-assertions-proof.md`
§§1.8–1.9 and `notes/lab-assertions.md` §§4.1, 4.6 and 4.11.
Write `J = ∃n. N` for the first invariant. The variant rule has the
following inputs in [`variant`](Variant/Thms.lean).

| Input | Reason |
| --- | --- |
| `ρ`, `hρ`, `wf`, `smaller` | Equivariant well-founded relation and partial typing of the first body at the decreasing back edge, as in `fix-unique`. |
| `hs`, `ht'`, `hh` | Common exits, second body at its invariant, change of entry. All partial. |
| `square`, `hx`, `hz` | The contracted equation and its two §4.1 typings. |
| `hu` | §4.1 typing of the right side of the conclusion, `h[fix s t']`. |

The ordinal references in §4.11 are ambiguous. In the §4.6 display the
second body has its own line and the last line is the square. The proof
explicitly uses the square and unfolds the second loop. We take both
the square and the second-body typing as premises. The ordinary typing
of the **first** body follows by narrowing the back edge and hiding the
variant. Hence the left endpoint is typed. No determinism, nonblocking,
totality, transitivity, weakening law or ban on any base rule is needed.
`erase` and `variant_ungraded` accommodate independently chosen effects
by setting the effects on both input and output records to `Fx.none`.

The proof text contracts two further terms. The public
`RuleCorrespondence.derive_variant` asks for their typings as
`unfold'` and `plug`. We avoid both. The key is that stoup substitution
into `let k = k; t` stops at the new binder.

* [`unfold_let`](Simulation/Thms.lean) wraps the body in this identity
  let, uses fix-β, then removes the wrapper by congruence.
* `unique_let` uses the same wrapper with fix-unique.
  `variant_let` proves the equation with lets in both the premise and
  the conclusion. It needs **no** substituted typing.
* [`project_lab` and `project_reg`](Projection/Thms.lean) preserve
  grades and modes when replacing the stoup by the second projection.
  In the frame and read-only rules the unused component can first be
  given impossible entries, then narrowed. In effect transfer, both
  operands are typed, so stoup β transports the equation.
* `project_lab` supplies `h[snd k]` in
  `RuleCorrespondence.square_iff`. This converts the contracted square
  to the let square. A final stoup β uses `hu`.

This solves simulation without asserting general preservation of fix-β
or either intermediate typing. In particular, general stoup substitution
cannot be treated as a lemma of the unrestricted base calculus. See
[`Read.label_failure`](../BaseStructure/Read/Thms.lean).

## Branch, arrow and reset

These are the rules in `notes/lab-assertions.md` §§4.5, 4.9 and 4.11,
with the conventions of §4.1. The proof sketches are in
`notes/lab-assertions-proof.md` §§1.8–1.9. The pointwise β calculation
and single-hole rewrite adapt the earlier Silmaril proofs in
[`RuleCorrespondence`](../RuleCorrespondence/Thms.lean).

| Rule | Explicit source premise | §4.1 typings used | Derived step |
| --- | --- | --- | --- |
| [`branch_left`, `branch_right`](Branch/Thms.lean) | The scrutinee is the indicated injection wherever the precondition holds. | Original case and substituted branch. | `change_case` derives the case with the new scrutinee at the same mode and grade, including through read-only invariance. |
| [`arrow_ext`](Arrow/Thms.lean) | The two jumps agree in the argument context. | Both jumps there and both labels outside it. | `eta` types each expansion by abstraction, proves η at an unconstrained grade and transfers the original grade back. |
| [`ignores_weaken`](Reset/Thms.lean) | The label ignores precise `Q`, and `Q' ⊢ Q`. | The client at `P ∗ Q`, its old reset there, and its new reset at `P ∗ Q'`. | Precision of `Q'` and typing of the client at `P ∗ Q'` follow. `absorb_entry` composes the two canonical resets before introducing the client by a stoup let. |

For the case rule, carry the pure scrutinee equality down the proof as
an additional conjunct. It restricts both branches and passes through
frames, invariants and existential witnesses. Sub-effect steps may depend
on the old precondition. Equality at the smaller domain lets the rewritten
case inherit the old grade without a monotonicity assumption.

For the reset proof we use [`EffectSubst`](../BaseStructure/Defs.lean)
to type the havoc and lift its equation across two **unit** binders.
This is an explicit algebraic assumption beyond the minimal Lean
`EffAlg` record. It implements substitution laws related to §1.5,
including preservation of effect predicates. The instance
`BaseStructure.heapSubst` supplies it for heap effects. The proof
rebuilds the bare reset at the argument binder. Neither the client,
its reset nor the input equation needs a weakening certificate.

### When the endpoint typings themselves follow

* With [standard heap effects](Heap/Thms.lean), for any operation
  contracts, `select_left` and `select_right` derive **both** the
  substituted typing and the equation using
  [root value β](../BasePreservation/RootBeta/Thms.lean).
* `loose_label` weakens a typing while forgetting its output grades.
  `expand_arrow` recovers the exact grade and mode for η.
  `reset_weaken` derives both reset typings and the equation.
  These one-sided results omit `roInv` in the client typing. This
  additional restriction is absent from the endpoint-based proofs.
  Replacement is allowed throughout.
* With standard heap effects and an empty region axiom table,
  [equations imply loose typings](../BasePreservation/Endpoints/Thms.lean).
  In [`Criteria`](Criteria/Thms.lean), `arrow_iff` leaves exactly the
  two label typings given the jump equation. `ignores_iff` leaves
  exactly the new reset typing given the old equation, precision and
  entailment. `variant_iff` leaves exactly the final `h[fix s t']`
  typing given the square, decreasing body and the three ordinary
  typings. Each criterion is necessary and sufficient in the original
  system, including `roInv` and `replace`.

## Public import and checks

Run `lake build --wfail +Silmaril.SSA.BaseRuleRepair.Thms` and
`lake env leanchecker --fresh Silmaril.SSA.BaseRuleRepair.Thms`.
Save the following as `Client.lean` and run
`lake env lean -DwarningAsError=true Client.lean`.

```lean
import Silmaril.SSA.BaseRuleRepair.Thms

open SSA SSA.Ref SSA.BaseRuleRepair

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {l k : S.LTy}
  {L : LTyR I Γ l} {K : LTyR I Γ k} {s : RTm I Γ l (.lab k)}

-- A block that immediately selects the common exits.
example (hs : Der Sg E (.lab .part L s K)) :
    Der Sg E (.eqLab L (.fix s (.fst .stoup)) s K) := by
  have body : Der Sg E (.lab .part (.prod K K) (.fst .stoup) K) := .fst .stoup
  have q := Der.pair hs (.fix hs body)
  exact (unfold_let hs body).transLab
    ((Der.stoupBetaLab (.sletLab q body) q.fst).transLab (.andBeta1 q.fst hs))

-- The argument may carry names. The hypothesis of extensionality
-- already compares two typed jumps.
example {A : S.Ty} {Q : Assn I (A :: Γ)} {φ : Fx}
    {v : RTm I Γ l (.lab (.arr A))} {ε : E.E (A :: Γ)}
    (d : Der Sg E (.lab .part L v (.arr A Q φ)))
    (j : Der Sg E (.reg .part L.wk (.app v.wk (.var .z)) Q ε)) :
    Der Sg E (.lab .part L (.lam (.app v.wk (.var .z))) (.arr A Q φ)) :=
  (eta d j).1

#check select_left
#check ignores_iff
#check variant_iff
#check variant_ungraded
#print axioms variant
```
