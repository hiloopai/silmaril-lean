# Comparing six SSA model notes with Lean

**[Neel Krishnaswami][notice]** wrote the notes and the original Lean development
of *ssa-v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
The [port][port] preserves that development. This supplement compares
mathematical claims in six files of `notes/` at that pin. The discard,
fractional inhale, segment coverage, single-cell, integer-loop and finite
derivation proofs below are new Silmaril work. See the [source credits][credits]
for the background results.

## heap-monad

* **§§1–3.** [Families and names][slice] cover (P1–5), (M1–4),
  simultaneous freshening and the restriction quotient. Domain determines
  disjointness. Support also includes names in stored values. The §2.1
  predicate map needs equivariance on inhabited inputs. In §2.5
  `tensorIso` and `wandIso` prove both dependent formulas, including the
  conjectured product. In §2.6 there are two truth values per fibre,
  while global truth values are invariant sets of heaps. One nonempty
  footprint prevents a fibrewise binary operation from implementing separation.
* **§§4.1–4.5.** [Local heaps][local] prove the Kleisli laws, all four
  strength equations, interchange and symmetry for both modes. The
  Cartesian obstruction uses an inhabited cell. The [discard remark][discard]
  (444–459) has a different scope. Pure discard exists iff every footprint
  is empty. Total computation into the separating unit is isomorphic to the
  terminal family. Partial computation adds one distinct bottom per fibre.
* **§§5–6.** A single restricted result works for every frame.
  `realises_unique` and `realises_realise` give both directions.
  `separate` compares the orders on extensions of the joint footprint.
  The continuation result requires realization at every argument.
  The canonical global identity checks ownership. The §5.4 ordinary
  powerset precondition requires nonempty results and allows dependence on
  the frame. The probe, address reuse and overwrite examples distinguish
  its orders. [Further results and limits][resources] include partial
  iteration, algebra closure and the failure of the proposed pointwise PER tensor.

## lab-assertions-ideas and lab-assertions-powerset

These calculi share a fault that masks all returns. An empty result set
carries no separate observation of possible divergence. **Ideas** compares
heaps in the precondition. **Powerset** compares all their extensions.

* **Ideas §§1–4.** [Bare equations][ideas] recover behaviours by testing
  safety and complements of singletons. Locality gives framed typing.
  Framing equality can fail even when each final heap is unchanged
  (allocate, free, return the address). Entry guards recover agreement.
  Typed equality also requires safety and exit guarantees. An exit guard
  alone misses faults.
* **Ideas §5.** The [nine single-cell equations][cell] include faulting
  inputs. RR, RW, WR and WW specialize the Plotkin–Power laws.
  AR and AW retain the address. AF discards it and requires infinite
  addresses for validity on all finite heaps. WF and RF discard the
  preceding write and unused read respectively. Forwarding through a
  local call preserves a framed cell. Exchange by strict locality
  excludes reuse across the two calls.
  Ownership alone does not justify deleting a repeated call
  (`flip_not_stable`). `Worked.correct` checks the zero-test example
  on actual regions. `Promotion.promote` compares block interpreters
  with structural nonescape and safe, strictly local calls. This proves
  equality of faults and finite returns through back edges. A general
  syntactic escape analysis and an infinite-trace comparison are outside it.
* **Powerset §§1–6, §7.1–3.** [Rules and model][pow] specialize the
  original typed syntax at each environment and input. Label
  subtyping reverses inclusion. The frame on an instruction can be
  consumed by its continuation. Contract ghosts precede the result.
  `eq_remove_frame` and `proves_lab` work pointwise with arbitrary
  covers. The finite results below distinguish two readings of §1.3. M1–6
  give continuous bind, least iteration, composition and simulation.
  Bind preserves the empty right supremum only at safe inputs. This is
  why the simulation must be safe even at approximation depth zero.
  M7–8 use separate footprints and independence across regions.
  [Region exchange][exchange] derives the single-exit rule even through
  loops, given the primitive exchange schemas and a common continuation.
  T1–3 use valid contracts and equations. In §5.3
  [choice and assume][transform] realize a relation. Testing an extension
  cannot acquire the tested resource. Inhale instead adds a resource
  and can lose the identity of the original input.
* **Powerset S2–S4 (1316–1332), all predicates.**
  [Weakening and substitution](../../ssa-powerset-structural.md)
  transport a single finite typing or equation proof. For equations,
  weakening and value substitution need substitution-stable leaves.
  Stoup substitution uses one fixed ghost sort per instruction and
  allows arbitrary leaves and frames in both proofs.
* **Powerset S5 for typing and S6 (1333–1350), fixed syntax.**
  [`PowersetSyntax.typing_iff_normal`][syntactic] orders every finite
  typing of the original `SSA.LTm`. In §§3.5–6 order the steps as
  syntax rule, stoup narrowing, existential closure, finite disjunction
  (meet for labels), then input consequence. Only regions have the
  empty disjunction. `Normal.frame` eliminates standalone framing.
  In a branch, equality substitution suffices to push the test onto
  the owned heap (`Entails.frame_eq`). In a loop the given invariant
  is framed. No new predicate or greatest invariant is needed.
  [`op_inversion`][syntactic] is an equivalence. The input entails a
  finite disjunction of clauses of the form `∃ ys. Pre[v,e] ∗ F`.
  Each has a normal proof of the continuation at `Post[v,e,x] ∗ F`
  with the requested exits. Neither `e` nor `F` mentions `x`.
  Parameters are fresh for the program and exits. They are local to
  each disjunct.
* **S6 and the order of quantifiers.** [`typing_of_prenex`][prenex]
  also accepts one shared prefix `∃ ys. ⋁ᵢ (Pre[v,eᵢ] ∗ Fᵢ)`.
  [`PrenexExample.normal` and `no_prenex`][prenex] refute its necessity
  under E1–E5, even with arbitrary new frames and ghosts. Add two
  instructions on unit. The first takes a ghost `g` and changes
  `entry(g)` to `exit(g)`. The second requires
  `exit(c) ∨ ∃ y. exit(j(y))`. Type the composite under the analogous
  disjunction of entries, using ghosts `c` and `j(y)` respectively.
  In one test of the schemas the sort of `y` is empty, so a shared
  prefix cannot bind it. In the other test only the second entry
  passes. A ghost variable could supply its value, but the entire
  resource is owned. At the empty resource the frame cannot exclude
  a third ghost whose post defeats the second instruction. Both
  tests respect E1–E5. They constrain finite proofs and make no
  claim about which operations satisfy their contracts on real heaps.
* **What entailment means here (§§1.3, 3.2, 4.2).** The note leaves
  the grammar open and lists expected properties of entailment.
  [`Entails (bare D)`][schemas] instantiates E1–E5 on finite sorted
  formulas, with `SSA.VEqv` for pure values. E3 includes the stated
  empty-join law `⊥ ∗ F ⊢ ⊥`. Binary join preservation alone would
  not imply it. Implication, universal quantification and wand are
  available in formulas without extra proof rules. `ValueSequents`
  admits E4 for a supplied pure theory. Normalization allows *any*
  additional sequents, including none. Soundness in a particular
  model would require valid sequents and contracts.
* **Why the oracle matters.** [`Heaps.pre_denote` and `post_denote`][syntacticHeap]
  compare all four formula contracts with §6. For read followed by
  jump, `read_owned` derives typing on `l ↦ −`. Add the disjunct
  `∃ (_ : 0). emp`. `padded_input` proves the same set of heaps,
  `cell_mem_padded` exhibits a heap and `read_correct` proves
  correctness. Yet `read_not_padded` excludes **every** finite bare
  typing. The proof uses a two-valued test of the schemas that
  forgets binders and rejects cells. It even respects all pure
  equations. `read_of_zero_empty` shows that one extra entailment
  suffices. `read_oracle` takes valid inclusions on this same syntax.
* **Powerset S6 with all predicates.** [Finite normalization][normal] uses the
  fixed ghost sort of §1.1 and the full predicate reading of §1.3.
  `finite_iff_normal` rebuilds a single finite typing tree. Each
  instruction is followed by one existential over its ghost sort,
  then input consequence. For each ghost the frame can contain exactly
  the heaps whose addition to **every** contract result meets the
  continuation's calculated requirement. `op_inversion` and
  `op_continuation` give both the input test and one proof of the
  continuation. An empty ghost sort forces empty input. For loops
  the oracle can name the greatest invariant. `heap_iff` proves
  completeness of finite typing for the four heap contracts, even with
  finite address spaces. This gives S5 for finite typings.
* **Powerset S8 (1371–1376).** [Finite lifting][lift] works under
  the same oracle. Given a simple equation, `proof_iff_typing` needs
  just one endpoint typing. For pure uniformity, pull the greatest
  target invariant back along the change of state. Normal typings
  give the premises of congruence under each binder and ghost.
  No extra equations or computation extensionality are needed.
* **Powerset S5 and S9.** [`Free.frame`][frame] proves admissibility
  in finite equations with normal typings, including the §4.6 rule
  with an effectful state map. Signature leaves must allow framing.
  `schemas_stable` proves this for the footprint test of §4.7.
  With pure uniformity `finite_iff_free` also gives both translations
  to the earlier `PowersetC1.Finite.Proof`. `Free.sound` specializes
  to the pointwise model even with effectful simulation. Reflection
  to simple λ_lab fails by **one** simulation. A separate finite proof
  uses only rewriting when the fixed interpretation identifies two
  symbols. Neither example needs instruction equations. The fixed-syntax
  proof above concerns typings. It does not transfer S8, equation
  framing or semantic relative completeness to bare E1–E5.
* **Ideas §§6–7, powerset §7.4–8.** The [integer template][integer]
  proves the §6.3 Π⁰₂ lower bound for both judgements. Three fixed
  pure symbols suffice. The varying unary numeral codes a machine.
  Equality to jump on all inputs tests totality. [C0 for varying
  interpretations][transform] uses a different template and requires
  a class containing the numerical witness.
* [Ideas A–D][ideas] separate guarded abstract completeness, two
  counterexamples, finite-state decision and relative completeness.
  [Powerset C1][c1] refutes reflection even of a finite guarded proof
  to §4. The proposed alternative abstract class is unspecified.
  [C2–4][transform] distinguish the loop-free bit counterexample,
  the unit action with a **common contract**, and Ext with derivable
  endpoint typings. [C3 with varying contracts](../comparisons/powerset-flowcharts.md)
  also fails when a guard varies with the ghost interpretation, even
  if every unit action occurs somewhere. With fixed inputs and exits,
  freely varying actions give pointwise control derivations.
  Ext alone cannot supply missing typings. For the four contracts,
  [`HeapTheory.complete`][c4] needs all predicates and valid
  schemas. The proof for all six uses infinite addresses for AF.

## lab-sigma

* **§§1–4.** [Observable tests][sigma] give both Boolean classifications,
  the lifting and its value on the terminal object for presheaf dominances.
  On full powersets preservation of arbitrary joins characterizes relations.
  Adding binary meets characterizes partial functions. The demonic
  characterization by finite meets and directed unions gives **finite**
  outcome sets. For internal presheaf tests the representation
  uses indexed unions and observable
  equality on outputs. Even joins and binary meets together can fail to
  recover a point on upper sets of the naturals. A dominance need
  not contain false. Semidecidable tests need effective indexing for
  a general countable union rule. A semidecidable join relation
  suffices for separation in that setting. Wand can fail.
* **§§4–8.** May success means some finite return, even in the presence
  of other divergent branches. Liberal partial correctness tests all finite
  returns. Classical complement duality also holds for nondeterministic
  relations. A tagged exit can distinguish faults from no returns.
  `powerset_agrees` transfers agreement to restricted tests of the
  **same reified behaviours**. It cannot recover successes masked by faults.
  Under observability, invariants suffice for the liberal reading and
  shortest successful runs give a semantic rank for may. Least iteration
  follows under additional closure hypotheses. Upward tests distinguish
  deterministic heaps and leaks, but nonempty downward assertions admit
  the empty heap and cannot ensure a safe read. Renaming outside a *fixed*
  support preserves tests with that support.
  Varying the support allows every singleton. The effective topos, proposed
  guarded lifting, garbage abstraction and syntactic completeness with
  restricted tests remain design questions.
* **§7 (268–269).** The [integer-loop lower bound][observation] holds
  for external may tests. Fix the tests and vary the integer input
  and heap. If one test accepts the unit return on one heap, comparison
  with jump is Π⁰₂-hard. Otherwise every code passes. Admissibility
  is a separate question. Both programs pull upward tests back to
  upward predicates on heaps. If truth is the only permitted test
  on **both** inputs and outputs, the loop is admissible exactly
  when the coded machine is total.

## lab-assertions-issues

* **§§1–3.** [Rule comparisons][rules] distinguish the adopted grades
  and lifting results from proposed changes of syntax. In particular,
  [unary feedback][designs] has identical tree denotation, an equation
  at the given partial typings, and both total typings from a common
  well-founded variant. This does not assert equality of arbitrary
  calculated grades or justify substitution through every effect premise.
* **§4.** [Ghost rules][resources] separate unrestricted choice, private
  names and generation. The unrestricted-choice congruence counterexample
  uses a discarded fresh name in place of the note's allocation and free.
  See the [actual guards for havoc][havoc]. In the [fractional example][half]
  (374–383), two equal half shares compose. The state mentions both the
  address and its payload. The assertion mentions only the address.
  Inhale succeeds iff the stored name equals the address. The original
  nominal finite-map algebra with agreement on names thus satisfies W1
  and fails W2. [State-aware inhale][designs] admits every adopted outcome
  and needs only compatibility for nonemptiness. It can return a free
  frame address. A calculus and full exchange theory for this alternative
  are proposals.

## lab-assertions-monad

* **§§1–2, Propositions 1–3.** [The four early conditions fail to
  imply left unit][coverage] (44–94). With one possible frame, a family
  can cover every finite sequence and have no exit, divergence or infinite
  coverage. Return can wait through the infinite sequence. Binding it to
  this family adds that observation. In this specialization
  `left_unit_iff` gives the exact missing condition. The proposed carrier
  therefore cannot support Propositions 2–3 as stated. [G1–3][traces]
  instead use computations fixed by waiting on both sides, named
  environments, and separate observations of divergence and infinite
  marked interaction. The named model omits the old fault flag.
  `Machine.seg` preserves return, bind and iteration with equivariance,
  no invention of names and W1.
* **§3.** [Resumptions][res] distinguish bounded finality at one
  environment from the image of trees at separating tests. Unrestricted
  finality and a single waiting bound across arbitrary named environments
  fail in the stated examples. These environments can have extra
  positions. The [bounded nominal frame functor](../../ssa-nominal-resumptions.md)
  is accessible and has final parameter coalgebras. With a neutral
  part, unrestricted families admit neither result. Individually
  invariant families on an inhabited part space preclude cartesian
  strength. The corrected coproduct assumes a lawful complete Elgot
  base with final parameter coalgebras and imposes no strength law.
* **§§4.1–4.9, 4.12.** [K1–8 and P0–8][pools] use precise transfers,
  known names, run tokens and synchronized moves. Lemmas 0–3 and
  Theorem 2 have successors for safe, fitting pools and supported,
  typed holes. Proposition 4 compares restricted exits and divergence
  with a still environment. Theorem 3 and §4.12 give closed outcome
  equality and inclusion respectively. The [converse fails][contexts]. For Proposition 5,
  [`Machine.TEq.equivS` and `Machine.TRef.leS`][bridge] give both
  the equality and ordered bridges at unbounded depth, with persistence,
  equivariance of actions and formulas, no invention and W1.
  Raw first-segment bisimulation alone can lose divergence.
* **§§4.10–4.13, §§5–6.** [Thread laws and counterexamples][pools]
  distinguish scoped fork/join from the false raw law, local total
  fork motion from motion past divergence, and the run-token laws
  from the earlier absence test. Two acquires can commute in the
  legacy observation while differing on deadlock. Uniqueness uses a
  well-founded variant. Unrestricted simulation fails because exhaling
  before a silent loop changes coverage. [Safe classes][quotient]
  admit general nominal iteration with a uniform bound on return names.
  Arbitrary many-to-one uniformity fails without it. Congruence for
  the stronger observation of blocking and unrestricted nonlocal fork
  motion remain outside these results.

## Reproduce the new comparisons

Save the Lean block as `Models.lean`. From the repository root run

```sh
for m in HeapDiscard.Thms FractionalInhale.Thms SegmentCoverage.Thms \
         PowersetLaws.Thms PowersetFrame.Thms PowersetObservation.Thms \
         PowersetSyntax.Heap PowersetSyntax.Prenex; do
  lake build --wfail +Silmaril.SSA.$m
  lake env leanchecker --fresh Silmaril.SSA.$m
done
lake build --wfail +Silmaril.SSA.RuleCorrespondence.Designs
lake env lean -DwarningAsError=true Models.lean
```

```lean
import Silmaril.SSA.HeapDiscard.Thms
import Silmaril.SSA.FractionalInhale.Thms
import Silmaril.SSA.RuleCorrespondence.Designs
import Silmaril.SSA.SegmentCoverage.Thms
import Silmaril.SSA.PowersetLaws.Thms
import Silmaril.SSA.PowersetFrame.Thms
import Silmaril.SSA.PowersetObservation.Thms
import Silmaril.SSA.PowersetSyntax.Heap
import Silmaril.SSA.PowersetSyntax.Prenex

open Silmaril.SSA

#check HeapLocal.totalUnitIso
#check AssertionPowerset.Heap.alloc_read
#check PowersetLaws.valid_iff_bare
#print axioms PowersetLaws.bare_pi2_hard
#check PowersetNormal.finite_iff_pointwise
#check PowersetNormal.op_inversion
#check PowersetFrame.Free.frame
#print axioms PowersetFrame.simulation_not_conservative

#print axioms PowersetSyntax.typing_iff_normal
#check PowersetSyntax.op_inversion

open PowersetSyntax PowersetSyntax.PrenexExample in
example {B : Base} (E : Existing B) :
    Typing (bare B.lang) (contracts E) (code B) [] (names B) (allowed .entry) (fun _ => .top) ∧
    ¬ ∃ V, Entails (bare B.lang) (allowed .entry) V ∧ Prenex (step E) [] (names B) V (fun _ => .top) :=
  ⟨(normal E).typing, no_prenex E _⟩

open PowersetSyntax PowersetSyntax.Heaps in
example (B : AssertionPowerset.HeapTheory.Data) [DecidableEq B.Loc] :
    B.spec.Correct (readJump B) (input B (padded B)) (fun _ _ => Set.univ) ∧
    ¬ Typing (bare (lang B)) (contracts B) (readJump B) (params B) (names B)
        (padded B) (fun _ => .top) := ⟨read_correct B, read_not_padded B _⟩

open PowersetSyntax PowersetSyntax.Heaps in
example (B : AssertionPowerset.HeapTheory.Data) (F : Form (lang B) (params B)) :
    Normal (bare (lang B)) (contracts B) (readJump B) (params B) (names B)
      ((owned B).star F) (fun _ => Form.top.star F.up) :=
  (read_owned B).frame F

open PowersetObservation in
example (n : ℕ) : Equation {Set.univ} n ↔ PowersetLaws.Valid n :=
  (equation_iff _ n).trans (imp_iff_right ⟨Set.univ, rfl, SSA.SepAlg.emp, trivial⟩)

open PowersetObservation in
example (n : ℕ) : Equation {∅} n := by simp [equation_iff]

-- Unfold the search once, even for a code that can diverge.
open PowersetLaws in
example (n : ℕ) :
    PowersetC1.Finite.Proof integers.spec (fun _ _ _ _ => False) (I := Unit)
      (search n) (.app ((round n).ssubst (.pair .stoup (.fix .stoup (round n)))) (numeral 0))
      (fun _ _ _ => Set.univ) (fun _ _ _ => Set.univ) := by
  apply (PowersetNormal.heap_lift_iff integers (a := search n)
    (.app_congr (.fix_beta .stoup (round n)) (.refl (numeral 0))) _ _).mpr
  rintro _ ⟨⟨⟩, x⟩ ⟨⟩
  by_cases h : ((Denumerable.ofNat Nat.Partrec.Code n).eval x.toNat).Dom
  · rw [halts h]
    exact AssertionPowerset.triple_ret (fun _ => Set.univ) _
  · rw [diverges h]
    exact fun _ _ _ _ _ => Silmaril.Relational.UB.Catastrophic.wp_bot

open FractionalInhale in
example : SSA.inhaleSet (request 2) (half 2 7) = ∅ :=
  blocked (by decide : (7 : Nat) ≠ 2)

open FractionalInhale SSA.RuleCorrespondence in
example : (stateInhale (request 2) (half 2 7)).Nonempty :=
  (stateInhale_iff _ _).mpr ⟨7, _, _, rfl, halves_join (2 : Nat) 7⟩

open SegmentCoverage in
example : Conditions finiteOnly ∧ bind (ret ()) (fun _ => finiteOnly) ≠ finiteOnly :=
  ⟨finiteOnly_conditions, left_unit_fails⟩
```

[notice]: ../../../../../NOTICES/KrishnaswamiSSA/README.md
[port]: ../../../../../Silmaril/SSA/Krishnaswami/Thms.lean
[credits]: ../papers.md
[slice]: ../../../../../Silmaril/SSA/HeapSlice/README.md
[local]: ../../ssa-heap-local.md
[resources]: ../comparisons/resources.md
[discard]: ../../../../../Silmaril/SSA/HeapDiscard/Thms.lean
[ideas]: ../../../../../Silmaril/SSA/AssertionIdeas/README.md
[pow]: ../../../../../Silmaril/SSA/AssertionPowerset.md
[transform]: ../comparisons/transformers.md
[c1]: ../../ssa-powerset-c1.md
[c4]: ../../../../../Silmaril/SSA/AssertionPowerset/HeapTheory/Thms.lean
[exchange]: ../../../../../Silmaril/SSA/RegionExchange.md
[integer]: ../../../../../Silmaril/SSA/PowersetLaws/Thms.lean
[prenex]: ../../../../../Silmaril/SSA/PowersetSyntax/Prenex.lean
[syntactic]: ../../../../../Silmaril/SSA/PowersetSyntax/Thms.lean
[schemas]: ../../../../../Silmaril/SSA/PowersetSyntax/Logic.lean
[syntacticHeap]: ../../../../../Silmaril/SSA/PowersetSyntax/Heap.lean
[normal]: ../../../../../Silmaril/SSA/PowersetNormal/Thms.lean
[lift]: ../../../../../Silmaril/SSA/PowersetNormal/Lift.lean
[frame]: ../../../../../Silmaril/SSA/PowersetFrame/Thms.lean
[cell]: ../../../../../Silmaril/SSA/PowersetLaws/Heap.lean
[sigma]: ../../../../../Silmaril/SSA/AssertionSigma/README.md
[observation]: ../../../../../Silmaril/SSA/PowersetObservation/Thms.lean
[rules]: ../comparisons/rules.md
[designs]: ../../../../../Silmaril/SSA/RuleCorrespondence/Designs.lean
[havoc]: ../comparisons/havoc-allocation.md
[half]: ../../../../../Silmaril/SSA/FractionalInhale/Thms.lean
[coverage]: ../../../../../Silmaril/SSA/SegmentCoverage/Thms.lean
[traces]: ../comparisons/traces.md
[res]: ../../ssa-resumption-model.md
[pools]: ../concurrent.md
[contexts]: ../comparisons/contexts.md
[bridge]: ../../ssa-pool-bisim.md
[quotient]: ../../../../../Silmaril/SSA/QuotientIteration/README.md
