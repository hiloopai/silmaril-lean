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

### Both inlined typings can fail with every simulation premise in place

[`Inlining`](Inlining/Thms.lean) instantiates the
[standard-heap fix-β counterexample](../BasePreservation/FixBeta/Thms.lean).
The input owns a known zero cell. The block observes that *some* zero
cell exists, then takes the common exit. The exit reads the known
address. Typing the block uses read-only invariance. Inlining puts
the read inside the observation, where its typing would need to
handle a zero cell at a different address.

Take two copies of this loop, the empty order on unit and
`h = stoup`. `read_exit`, `read_smaller` and `read_square` supply
the premises, including the reassembled record in the contracted
square. `inlining_failure` supplies the final endpoint and refutes
both `unfold'` and `plug` even with all grades forgotten. They
coincide in this instance. The example below applies `variant`
to these exact premises. Thus the unrestricted partial fix-β
typing assertion in proof §1.8 fails even here. The simulation
conclusion itself holds.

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
| [`ignores_weaken_units`](Reset/Thms.lean) | The label ignores precise `Q`, and `Q' ⊢ Q`. | The client at `P ∗ Q`, its old reset there, and its new reset at `P ∗ Q'`. | Precision of `Q'` and typing of the client at `P ∗ Q'` follow. `absorb_entry_units` composes the two canonical resets before introducing the client by a stoup let. |

For the case rule, carry the pure scrutinee equality down the proof as
an additional conjunct. It restricts both branches and passes through
frames, invariants and existential witnesses. Sub-effect steps may depend
on the old precondition. Equality at the smaller domain lets the rewritten
case inherit the old grade without a monotonicity assumption.

The reset proof uses just [`UnitGrades`](Reset/Defs.lean). Weakening
twice by **unit** must preserve the two closed expressions
`inhale` and `exhale · (inhale · inhale)`. These identities implement
weakening of constant effect expressions (§1.5). They are extra laws
for Lean's minimal `EffAlg` record. They hold by reflexivity for
standard heap effects. `unit_grades` derives them from the more general
[`EffectSubst`](../BaseStructure/Defs.lean) used by `absorb_entry`
and `ignores_weaken`.

The two units are the exhale and inhale witnesses. The proof rebuilds
the canonical jumps and reset under substitutions, using the total
refill rule with the removed resource as a witness. It uses the
closed effects to type one or two successive refills, and rebuilds
argument β inside the two unit binders. No global predicate
preservation, substitution law for actions, weakening of the client
or weakening of the input equation is required.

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
  system, including `roInv` and `replace`. The companion
  [`variant_ungraded_iff`](Ungraded/Thms.lean) from
  [#12691](https://github.com/hiloopai/silmaril-lean/pull/12691) gives
  the criterion at independently chosen grades.

## Equality at a meet or an existential record

Base §4.11, theory §1.9 and proof §1.9 propose projecting the two
labels, applying them to a new variable at each arrow, using disjunction
or an existential on the resulting regions, then reconstructing the
record. §4.1 gives the typings **in the contexts of the equations**.
Unlike extensionality, the premise here is a label equation outside
the entry binder. Getting the jump equation inside it takes more work.

[`TypedEquation`](Records/Defs.lean) packages the original `Der`
equation with its two partial typings at unconstrained entry grades.
`arguments` lists the argument sorts of the record leaves.

* [`meet_entries`, `hide_entries`](Records/Thms.lean) derive the
  conclusion and both its typings. They request the typed premises at
  the entry binders only. For `hide_entries` the argument is inserted
  **behind** the witness. These are additional transport hypotheses.
  No algebraic law is needed. Hide the witness at label level before
  typing each jump and at region level when combining the equations.
* [`meet_supported`, `ex_supported`](Support/Thms.lean) discharge
  transport for arbitrary derivations, including replacement, if every
  entry argument has empty nominal support. The environment and
  existential witness may carry arbitrary names. These two theorems
  take `EffectSubst` to reindex the derivations. The older
  `ex_entries` signature also accepts it.
* With the [original standard contracts](StandardRecords/Thms.lean),
  `meet_at_arguments` and `ex_at_arguments` need only the original
  and ordinarily weakened **equations**. Both endpoint typings and
  the exchange of witness and argument follow. `meet_tracked` and
  `ex_tracked` allow arbitrary arguments and witnesses, including
  names, when the derivations pass the
  [input-sensitive or producer tests for replacement](../BasePreservation/Live/Defs.lean).
  This includes the earlier fragment excluding replacement.
* `meet_obstruction` and `ex_obstruction` reduce any failure for
  the original standard contracts to a genuine failure of weakening
  at some replacement site. [`Live.obstruction`](../BasePreservation/Live/Thms.lean)
  then forces a newly visible name and surviving private support.
  This is a necessary condition. Unrestricted derivability of the
  final two record rules for name-carrying arguments remains unsettled
  here. Their semantic equivalences are
  [`label_meet_iff` and `label_ex_iff`](../RuleCorrespondence/Labels.lean).

### Where the proposed proof can fail

[`pointwise_failure` and `witness_failure`](Binder/Thms.lean) use
[an alternative valid allocation specification](../BaseStructure/Weakening/Defs.lean).
It permits storing a different pointer. Suspend a closed replacement
equation behind a unit thunk and give the label an unused location
argument. Both labels are typed and their equation is derivable.
Its pointwise instance in the location context is **underivable**.
A unit witness preserves the label premise but cannot rescue that
pointwise step. The proof redirects allocations to the new variable
and uses soundness to distinguish the resulting programs.

This disproves a step of the sketch for general contracts. It leaves
the final meet and existential rules open. In fact, one can repeat
the same premise for the meet or hide the unused unit witness and
the original label equation already gives the result. Under the
original allocation specification, `pointwise_standard` proves
the very jump equation that failed with the alternative specification.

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

-- No restriction on replacements or on names in the environment.
example {T U : LTyR I Γ (.arr .unit)} {t u : RTm I Γ l (.lab (.arr .unit))}
    (g : BaseStructure.EffectSubst E) (d : TypedEquation Sg E L t u T)
    (e : TypedEquation Sg E L t u U) : TypedEquation Sg E L t u (T.meet U) := by
  apply meet_supported g _ d e
  intro C h
  simp only [arguments, List.mem_singleton] at h
  subst C
  exact Std.supp_punit

open Nom BasePreservation BasePreservation.FixBeta

-- All premises of the contracted simulation hold simultaneously
-- in the original standard heap, even though neither round is typable.
example (N : Type) [DecidableEq N] [Infinite N] :
    let f := RTm.fix (Read.exit N) (Read.body N)
    Escape.Proven (.eqLab (Read.out N) f f (readVariant N).ex) := by
  let ρ : (Std.model N).ty .unit → (Std.model N).ty .unit → Prop := fun _ _ => False
  have stable : ∀ (π : FinPerm N) m n, ρ m n → ρ (π • m) (π • n) := fun _ _ _ h => h
  have wf : WellFounded ρ := ⟨fun a => ⟨a, fun _ h => h.elim⟩⟩
  obtain ⟨body, packed, e⟩ := read_square (𝔸 := N)
  obtain ⟨identity, loop, _, _⟩ := inlining_failure (𝔸 := N)
  exact variant (t := Read.body N) (h := .stoup) ρ stable wf
    (Der.forgetLab (read_smaller ρ stable)) (Der.forgetLab read_exit)
    body (Der.forgetLab identity) packed body (Der.forgetLab loop) e

#check pointwise_failure ℕ
#check pointwise_standard ℕ
#check witness_failure ℕ
#print axioms inlining_failure
-- For standard heap effects, the two closed-effect identities hold
-- definitionally. There is no substitution premise in this proof.
example (N : Type) [DecidableEq N] [Infinite N] : UnitGrades (HeapTypicality.effects N) :=
  ⟨rfl, rfl⟩

#check ignores_weaken_units
#check hide_entries
#check variant_ungraded_iff
#check select_left
#check ignores_iff
#check variant_iff
#check variant_ungraded
#print axioms variant
```
