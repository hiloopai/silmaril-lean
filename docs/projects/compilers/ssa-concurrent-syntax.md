# Neel Krishnaswami’s concurrent SSA calculus

**Neel Krishnaswami** designed the calculus and wrote the Lean development
and proofs in *ssa-v2*. This extension uses his work with his permission.
The source revision is `80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [attribution notice](../../../NOTICES/KrishnaswamiSSA/README.md),
[public port and scholarly references](../ssa-krishnaswami.md#sources-cited-by-the-development),
and Ghalayini and Krishnaswami’s
[*The Denotational Semantics of SSA*](https://arxiv.org/abs/2411.09347v2).
The third-party works retain their own attribution and terms.

The starting points are Krishnaswami’s `notes/concurrent/theorems.md` §6.1,
`proofs-syntax.md`, `syntax.md` §§1–3 and `equations.md` §4 in the same
directory. The original definitions, rules and results are in `SSA` and
`SSA.Ref`. The constructions and proofs below are Silmaril additions in
`SSA.ConcurrentSyntax`. The port and its rule sets are unchanged.

## Using the results

Import [`Silmaril.SSA.ConcurrentSyntax.Thms`](../../../Silmaril/SSA/ConcurrentSyntax/Thms.lean).
The [definitions](../../../Silmaril/SSA/ConcurrentSyntax/Defs.lean) specify
the hypotheses and distinguish three questions.

| Question | Result |
| --- | --- |
| Can the program be expressed in λ_lab by dropping its ghost binders? | `erasable_iff` gives an exact test. |
| Is the erased program derivably equal at the original refinement? | `erase_prefix` and `erase_contexts` give sufficient conditions. `exhale_separates` disproves the implication from successful syntactic erasure alone. |
| Are the two equational calculi interchangeable? | `lift_basic` and `lift_full` give forward translations. `reflect_region` and `reflect_label` give restricted converses. `nonconservative` refutes a converse for all models. |

`CTm T Γ l P` carries the value context, shape of the exit label (the
stoup) and result sort. A refined label type adds a resource domain and
effect predicates at each exit. `CDer` is derivability with the pinned
rules. `CDerOn` also specifies which rules a proof can use.
`CRule.NoRoInv` excludes `roInv`, `eqEffectReg` and `eqEffectLab`.
The Boolean index of a pinned equation permits thread laws when true.
The separate Boolean parameter of `Der` enables pure uniformity.

## S1. Shape and erasure

Shape is intrinsic to Krishnaswami’s syntax, including the seven thread
and lock constructors. His `LTm.emb` and `CTm.erase_emb` give a section
of `CTm.erase` (`lean/SSA/Conc/Embed.lean`).

`visible` follows the term with a partial variable renaming. Ordinary
binders lift it, including both variables of a pair. Ghost binders hide
their variable. Assertions are ignored, and a thread or lock constructor
fails the test. `value_pren_comp` and `label_pren_comp` prove composition
of the strengthening operations of `Lab/Strengthen`. `visible_eq`
identifies the test with erasure followed by partial renaming.
`erasable_iff` specializes to the entire input context. Successful
erasure commutes with `erase_ren`, `erase_wk`, `erase_subst` and
`erase_ssubst`. Stoup substitution requires success for both inputs.

## S7. Which side needs a typing proof?

The pinned `Conc/MetaBeta`, `MetaBetaLab`, `MetaEta`, `MetaEtaVal`,
`MetaRewrite`, `MetaLawLeft`, `MetaComm`, `MetaCommExhale` and
`MetaNewInhale` already cover β contractions, several η directions,
global value replacement, ghost commutations and failure of new-inhale.
In particular, Krishnaswami’s `CDerOn.prod_eta` contracts **value**
product η under `ThreadCongr`. Arrow β preserves predicate guarantees
and uses `WkBound`. Its two effects may differ.

| New result | Scope |
| --- | --- |
| `product_eta`, `mix_product` | Contract **label** product η or combine component typings. Both modes, exact predicates, all pinned rules. |
| `arrow_eta`, `arrow_expand` | Both directions at a partial arrow, even at an impossible domain or with no single effect representing the predicates. The input uses `NoRoInv`. The output may use eq-effect. |
| `dead_label`, `dead_arrow`, `live_forget`, `live_label` | Type an unreachable exit and admit semantic label subsumption with effects compared only at inhabited exits. `live_label` preserves the mode. |
| `check_typing`, `local_rewrite_fails`, `let_expansion_fails`, `product_expansion_fails`, `sum_expansion_fails`, `sum_contraction_fails` | Concrete observations over a two-element value type distinguish the two sides under the pinned global side conditions. Even allowing all rules and arbitrary output effects cannot repair the missing typing. |
| `fork_requires`, `newlock_requires`, `fork_join_expansion_fails` | A transfer must own the specified subresource. In the standard heap model, sequential code can start with an empty heap while its fork-join expansion asks for a precise cell. |
| `swap_fresh`, `move_fresh`, `new_new`, `new_action`, `new_observe` | Derive the two orders from a common body typing. An action or observation uses a witness and frame independent of the new name. Nested fresh binders preserve their effect and mode when swapped. |
| `fix_natural`, `fix_diagonal` | Construct both composite typings from compatible block invariants and substitution-closed laws. |

For product η the proof first inverts the pair and projections after
forgetting the requested effect predicates. This works through meet,
existentials, framing, sequencing and eq-effect. Meet combines the two
domains. The equation at the weaker type then transfers the exact
predicates back from the pair. The arrow proofs use the same transfer
principle. The conclusion is derivability in `CDer`.

The common-body and loop results do not invert an arbitrary derivation
of one composite. In particular an intermediate existential can name
part of the state before a fresh binder. The fork-join counterexample
addresses expansion only. There is no general elimination of the
typing premises for the read-only, uniqueness or thread laws here.

## S8. Lifting λ_lab equations

Krishnaswami’s `LAx.cder_reg`, `LAx.cder_lab` and `VEqv.cder_subst₁`
cover a single step. `typed_path` composes such steps in either
direction at an arbitrary fixed refinement when every vertex has a
typing there. Region effects can vary between vertices.

For proofs with arbitrary congruences and transitivity, choose a
closed assertion `D`. `inv` carries it through binders and `exits`
places it at each exit. `Within (Preserves Sg D) t` requires a
specification witness and frame for each **action symbol in t** at
every context and argument. Its precondition must follow from the
invariant and its framed postcondition must restore it.
`pure_within`, `within_all` and `preserves_emp` discharge common cases.
`type_invariant` constructs the partial typing under `CEffAlg.WkBound`.

Only the **endpoints** need this action condition. In the proof,
an unsupported action is replaced by a closed loop. This transformation
commutes with renaming and both substitutions, respects λ_lab axioms
and leaves the endpoints and pure label maps unchanged. It allows
transitivity through an intermediate containing an otherwise
unsupported action. The transformation is private to the proof.

* `basic_leqv` forgets the restriction on a `BasicEq` proof.
  `lift_basic` translates every λ_lab rule except `fix_unif` into
  `CDer`. `lift_region` and `lift_label` allow consequence and
  compatible refinements of the stoup and result.
* `lift_full`, `lift_full_region` and `lift_full_label` translate
  `LEqv` into `Der … true`. This adds a rule for a pure embedded
  label map, typed loop components, a typed composite and a commuting
  equation between the bodies. `disabled_iff` proves that switching
  off the added rule gives exactly `CDer`.

The source pin has measured uniqueness and no unmeasured uniformity
rule. These theorems leave open lifting at unrelated arbitrary
refinements from endpoint typings alone and admissibility of
unmeasured uniformity in the pinned system.
