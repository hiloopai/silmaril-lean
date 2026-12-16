# SSA calculi, λRTL and the SSA-form machine RTL

This project collects Silmaril's effectful SSA calculi and the register-transfer
languages around them: the let-family calculi (let-seq, let-case, let-iter), λSSA,
λRTL (λSSA's dominator-tree syntax read with overwritable registers), a flat
three-address CFG with a validator, and the SSA-form machine RTL with its
translations to and from λSSA. It is the IR layer of the System V x86 lifting and
C correspondence problems: an IR function here has a semantics, a typed syntax and
checked translations, so a problem can state "this RTL/λSSA function is a lift of
that machine function" against definitions a reviewer can read.

Every module is in the root `Silmaril` library; there is no executable.

The [LambdaIter family matrix](../../projects/logic/lambda-iter-family.md) records the assumptions of
the semantics comparisons and the forward flat SSA/RTL commuting square.

The [LetIter heap reindexing note](../../projects/logic/letiter-heap-reindexing.md) describes the typed
allocation dialect and its finite trace theorem.

For Neel Krishnaswami’s *ssa-v2*, see the [source revision index](../README.md#choose-a-source-revision) and the [topic guides](README.md).

## The calculi and translations

```mermaid
flowchart LR
  Seq["let-seq"] -->|"SeqCase (Raw)"| Case["let-case"]
  Case -->|"CaseIter (Raw)"| Iter["let-iter"]
  Case -->|"CaseSSA (Raw)"| LSSA["λSSA (Isotope)"]
  Acyc["acyclic λSSA (lexical)"] ==>|"ssaToRTL"| RTLa["acyclic λRTL (store, observed)"]
  RTLa ==>|"versionCoHom (V × ℕ, pair-lawful models)"| Acyc
  Acyc <==>|"toDBCoHom / ofDBCoHom"| DB["de Bruijn / locally nameless λSSA"]
  Acyc ==>|"acyclicToLoopSSA"| LoopSSA["λSSA with loops"]
  LoopSSA ==>|"loopSSAToRTL"| LoopRTL["λRTL with loops"]
  RTLa ==>|"flatten, validate"| CFG["flat three-address CFG"]
  CFG -->|"LirOp model"| Lir["Lir operators"]
  RTLa ==>|"lowerStraight, lowerCond (fragment)"| LirM["C-backend Lir small-step machine"]
  MRTL["SSA-form machine RTL"] ==>|"toLambdaSSA (iff)"| LSSA
  LSSA ==>|"ofLambdaSSA (on the RTL fragment)"| MRTL
  RTLa -.->|"open"| MRTL
  Seq ==>|"seqCaseCoHom (borrowing)"| Case
  Case ==>|"caseIterCoHom (borrowing)"| Iter
  Iter <==>|"iterSSAIso (observational, single exit)"| LSSA
  Iter <==>|"Bridge: equiv_iff, semantic_iff_semantic"| TIter["thesis λiter"]
  TIter ==>|"Syn.isInitial (Alg S); uniqueHomCategorical"| Freyd["strong Elgot Freyd models"]
  Freyd ==>|"kleisli_initial (Kleisli of a lawful Elgot monad)"| Kl["Kleisli model"]
  Iter -->|"quantitative refinement (Raw)"| QRef["refinement calculus and models"]
```

Double arrows are checked institution comorphisms, isomorphisms or checked
semantic translations; single arrows are Raw syntactic translations with their
own Raw soundness developments; the dashed arrow is an open obligation (below).
"thesis λiter" is the Raw port of the thesis formalisation (`Silmaril.Thesis`), a
second copy of the let-iter calculus beside `Silmaril.Isotope.LetIter`; the
bridge relates the two.

## Modules

| Area | Header | Contents |
| --- | --- | --- |
| λRTL, acyclic | `Silmaril.SSA.LambdaRTL.{Defs,Thms}` | `Region V L F` (values, operands, `let1`, `let2`, `case`, `join`, `br`), the lexical reading `evalSSA`, the store reading `evalRTL`/`evalObs`, `NoClobber`, `IsSSA`; agreement theorems and the clobbering counterexample |
| Institutions | `Silmaril.SSA.LambdaRTL.Institution.Defs` | `ssa R`, `rtlObs R`, `rtlFull R` over instruction-alphabet signatures, the comorphism `ssaToRTL R`, the Hets logic graph `hets R` |
| Loops | `Silmaril.SSA.LambdaRTL.Loop.{Defs,Thms}`, `.Loop.Institution.Defs` | `loop r ℓ x t` (a self-recursive `where`) over a lawful Elgot monad; frame lemma, agreement, necessity counterexample; `loopSSA`, `loopRTLObs`, `loopSSAToRTL`, `acyclicToLoopSSA` |
| Versioning | `Silmaril.SSA.LambdaRTL.Version.{Defs,Thms}`, `.Version.Institution.Defs` | `versionTop : Region V L F → Region (V × ℕ) L F` (fresh versions, live-ins packed through jumps), SSA-ness, soundness, `versionCoHom` |
| Names | `Silmaril.SSA.LambdaRTL.Nameless.{Defs,Thms}`, `.LocallyNameless.{Defs,Thms}`, `.Nameless.Institution.{Defs,Thms}`, `.Quotient.Defs` | de Bruijn and locally nameless presentations, `Supply V`, adequacy, round trips, α-equivalence, comorphisms both ways and their inverse pair modulo semantic equivalence |
| Flat CFG | `Silmaril.SSA.LambdaRTL.CFG.{Defs,Thms}` | three-address `CFG`, `flatten`, `toRegion`, relabelling, the syntactic validator `validate` |
| Lir operators | `Silmaril.Machine.LambdaRTLLir.{Defs,Thms}` | instruction alphabet `LirOp`, values `LVal`, `model : Model LirOp Option LVal` built from `Lir.Unop.eval`/`Lir.Binop.eval`; the validated `absDiff` example |
| λRTL to Lir | `Silmaril.Machine.LambdaRTLLir.Sim.{Defs,Thms}` | lowering of a word fragment of λRTL (straight-line `let1` code, then one `br` or one test-`case`) to `Lir` functions, with exact simulation theorems against the C-backend `Lir` small-step machine `Silmaril.Machine.Lir.step`/`Behaves` |
| Machine RTL | `Silmaril.Machine.RTL.Thms` | re-exports the SSA-form RTL (`Silmaril.Raw.Machine.RTL`: syntax, small-step and big-step semantics with call oracles, behaviours, dominance, `Lir` syntax, little-endian words), `toLambdaSSA` and `ofLambdaSSA` |
| RTL fragment of λSSA | `Silmaril.Machine.OfLambdaSSA.{Defs,Thms}` | `Shape`, `TmFits`, `RegionFits`, `RootFits`; correctness of `ofLambdaSSA` on the fragment and two counterexamples outside it |
| λSSA and the let family | `Silmaril.SSA.Isotope.Thms` | re-exports the Raw let-seq, let-case, let-iter and λSSA developments (`Silmaril.Raw.SSA.Isotope`: locally nameless syntax, typing, equational theories, monadic, operational, categorical and machine semantics, observations, the let-family translations); the reviewed λSSA headers `Silmaril.SSA.Isotope.{LambdaSSA,Types}` were already public |
| Elgot iteration | `Silmaril.Semantics.Elgot.{Defs,Thms}`, `Silmaril.Semantics.ElgotMonads.{Defs,Thms}` | `Iterate`, `LawfulElgotMonad` (fixpoint, naturality, codiagonal, uniformity); instances for `Part`, `SetM`, `StateT`, `ReaderT`, `ExceptT`, `OptionT`, `WriterT` |
| Categorical support | `Silmaril.Semantics.Categories.Thms` | re-exports Raw premonoidal, Freyd, distributive Freyd and Elgot-monad category theory used by the categorical let-iter semantics |
| Behaviours | `Silmaril.Semantics.Behaviour.Thms` | re-exports Raw labelled traces, contracts, refinement, the compilation relation `Implements`, simulation conventions and equivalence over `Silmaril.Machine.Behaviour` |
| LetIter denotational soundness | `Silmaril.SSA.Isotope.LetIter.Thms` | proof-relevant typed equations preserve direct monadic denotations and the corresponding categorical arrows in the Kleisli model of a lawful Elgot monad |
| LetParIter | [Use and model contract](../../projects/logic/letpariter.md) | Independent typed pairing in the shared let syntax, native feedback, and monadic soundness under explicit parallel laws |
| λSSA categorical semantics | `Silmaril.SSA.Isotope.LambdaSSA.Categorical.{Defs,Thms}` | expression and region denotation graphs, totality for exact typing, and uniqueness under the respective coherence hypotheses |
| Let-family institutions | `Silmaril.SSA.Isotope.Institution.Thms` | re-exports the Raw equational institutions of let-seq, let-case and let-iter, inclusion comorphisms with borrowing, syntactic initiality, refinement institutions and `eqToRef`, observational institutions and `iterSSAIso` |
| Native relational institutions | [Sequential Isotope institutions](../../projects/logic/isotope-relational-institutions.md) | Exact typed LetSeq, LetCase and LetIter equations, primitive relational models, and satisfaction under signature change |
| LetParIter institution | [Model and sentence API](../../projects/logic/letpariter-institution.md) | Exact native equations, strict Elgot model arrows, signature reducts, and satisfaction on the embedded LetIter fragment |
| Cross-tier institution adapters | [Comparison contracts](../../projects/logic/isotope-institution-adapters.md) | Exact witness maps, signature reducts, and satisfaction comparisons across six tiers |
| Free UB | [Construction and coverage](ssa-ub.md) | Fresh instruction symbols, a monad on ordered specifications, greatest elements in the initial syntax quotient, and a typed LetCase translation |
| Thesis initiality | `Silmaril.SSA.Thesis.Thms` | re-exports the Raw port of the thesis λiter and λcase (`Silmaril.Raw.SSA.Thesis`): `Syn.isInitial` in `Alg S`, equational completeness |
| Thesis categorical models | `Silmaril.SSA.Thesis.Categorical.Thms` | λiter derivations denoted in strong Elgot Freyd categories, `Alg.ofCategorical`, initiality into those models, non-vacuity of `Alg S` |
| Thesis Kleisli model | `Silmaril.SSA.Thesis.Kleisli.Thms` | the Kleisli category of a lawful Elgot monad as a λiter model: `TypingCoherent` and `LawfulModel` instances, initiality into it, and the instance at `Part` |
| Quantitative refinement | `Silmaril.SSA.Isotope.Refinement.Thms` | usage-annotated typing, rewrite theories, ordered constructor models, and strict categorical models of letseq, letcase and letiter |
| Let-iter bridge | `Silmaril.SSA.Isotope.Bridge.{Defs,Thms}` | term and context translations between `Silmaril.Isotope.LetIter` and the thesis λiter, preservation of typing, axioms and equivalence, agreement of the two completeness theorems |
| Dataflow | `Silmaril.Calculi.Dataflow.{Defs,Thms}` | round-robin (Gauss–Seidel) iteration over `Silmaril.Semantics.Dataflow` equation systems |

## Main results

See the [pinned LambdaSSA theorem crosswalk](lambdassa-theorem-crosswalk.md)
for the scope of the paper and Lean results and the conventional φ-node
to block-argument port plan.

λRTL and λSSA (acyclic), in `Silmaril.SSA.LambdaRTL.Thms`:

- `Region.evalSSA_congr`: the lexical semantics reads only free variables.
- `Region.evalRTL_frame`: λRTL writes only registers it assigns (bind-congruence
  form, any lawful monad).
- `Region.evalObs_eq_evalSSA`: under `NoClobber` the observable store semantics
  equals the lexical semantics; `Region.noClobber_of_isSSA` and
  `Region.evalObs_eq_evalSSA_of_isSSA` give it for dominance-scoped SSA.
- `clobber_counterexample`: without `NoClobber` the readings differ, so reading
  λRTL as λSSA by the identity is not semantics-preserving.

Loops (`Loop.Thms`), in every lawful Elgot monad: `Loop.Region.evalRTL_frame`,
`Loop.Region.evalObs_eq_evalSSA(_of_isSSA)`, the embedding lemmas
`evalSSA_ofAcyclic`/`evalRTL_ofAcyclic`, `selfClobber_counterexample` (the loop
clause of `NoClobber` is necessary), and `evalObs_eq_evalSSA_part` (the hypotheses
hold for `Part`).

Versioning (`Version.Thms`): `versionTop_isSSA` (every acyclic λRTL region becomes
dominance-scoped SSA), `versionTop_evalSSA` and `versionTop_evalObs`
(`(versionTop r).evalSSA m ρ = r.evalObs m σ` when `ρ (y, 0) = σ y`), assuming the
model is pair-lawful (`unpair (pair a b) = pure (a, b)`).

Deversioning (`RoundTrip.Thms`): `roundTrip_evalObs` compares acyclic λRTL with
its versioned region renamed back to the original register type. Both runs use
the same initial store and have equal computations of the exit label and
payload. The theorem assumes a lawful monad, a pair-lawful model, decidable
register and label equality, and infinitely many register names. Deversioning
fixes version-zero registers and injectively assigns the remaining versions
used by the region to fresh names.

For cyclic named CFGs, [`Cyclic.Versioning.roundTrip_run_obs`](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/RoundTrip/Thms.lean)
gives the same-store equality of the whole Elgot computation of the exit
label and payload. The mutable readback keeps each incoming packet and its
decoder. A block receives its live-ins in that packet, so decoding never
depends on stale register values. The result adds lawful Elgot iteration to
the acyclic assumptions and projects away the final store.

In the lexical-to-mutable-to-lexical direction, [`Cyclic.RoundTrip.runSSA_deversion_reversion`](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/RoundTrip/Thms.lean)
compares the original and re-versioned graphs in the same lexical environment.
The entry reads only version-zero names and each labelled body reads its free
inputs from its packet parameter. The general renaming theorem only requires
agreement on the entry's free inputs after renaming. The source can use a
handwritten packet layout, as in the [non-image back-edge regression](../../../Silmaril/Proofs/SSA/LambdaRTL/CFG/Cyclic/RoundTrip/Regression.lean).

[Named cyclic observational classes](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Comparison/Thms.lean)
fix the register and label types, instruction alphabet, value carrier and
lawful Elgot monad. Equivalence compares the entire exit-label and payload
computation for every pair-lawful model and every common store on the original
register type. Lexical entry inputs are the corresponding version-zero values,
and every block has a singleton packet context. `classEquiv` makes versioning
and deversioning inverse maps on these classes, including admitted handwritten
tables. The satisfaction theorems transport equations between classes in each
common model, with signatures held fixed.

[Named cyclic equation institutions](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Institution/Thms.lean)
use primitive alphabets as signatures and functions as renamings. The model
category at each signature is discrete on the pair-lawful models. Reduct
precomposes the primitive interpretation and preserves the packet operations.
Both signature actions preserve identity and composition and satisfy the
change-of-signature law on equations. `comparisonIso` is a natural isomorphism
of room functors over this signature category. Its sentence translations
commute with renamings on observational classes, with identity on models.

[Named cyclic refinement](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Institution/Refinement/Thms.lean)
uses the same signatures and the inclusion order on `Part`. A sentence
`lhs ≤ rhs` requires every terminating exit and payload of `lhs` to be
returned by `rhs` at the same store. Divergence and failure both give the
empty result, and the final store is projected out. Versioning and
deversioning give an order isomorphism on the observational classes and a
natural isomorphism of the two refinement institutions. The comparison
transports semantic refinement between the named interfaces.

[Plugging exit continuations](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Institution/Refinement/Plugging/Thms.lean)
is monotone in both the program and a pointwise ordered continuation on the
exit label and packet. A continuation can use a common external store. For a
raw handler called with the producer's final store, independence from that
store is equivalent to factoring through the observed label and packet.
A packet-closed continuation table has this property: each labelled body
reads its free inputs from the incoming packet, even across back edges.
With a store-reading continuation, a single discarded assignment suffices
to [distinguish equal classes](../../../Silmaril/Proofs/SSA/LambdaRTL/CFG/Cyclic/Institution/Refinement/Plugging/Regression.lean).

[Executable cyclic linking](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Link/Thms.lean)
uses finite input and output ports carrying one value of the common carrier.
Every private address names a packet-closed block. Linking allocates disjoint
private ranges and a forwarding block per intermediate port. The right stage
can loop within its own range and can exit through its public ports. Running
the resulting ordinary named CFG agrees with staged exit plugging.
Observational classes of these graphs form a category with the wire identity
and linker composition, which is monotone for terminating-result inclusion.

[The named refinement interpretation](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Link/Institution/Thms.lean)
widens private addresses to naturals and keeps public ports tagged. It maps
each packet arrow to one named program class per input port, with the packet
in the designated register. Refinement of the arrow agrees with named
refinement at every port. Primitive renaming commutes with the executable
linker and wire identity and acts by monotone functors on classes. The named
interpretations commute with this action. Versioning and deversioning
compare the images on classes. The ordinary versioner wraps internal
transfers in a carry tuple, including version-zero live-in slots at entry,
so the resulting syntax can have a wider entry interface than a single wire.

[Syntactic packet CFG simulation](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Link/Simulation/Thms.lean)
checks a finite map on private labels and preserves public exits. A source
block either matches a target block after relabelling or forwards its packet
unchanged to the same mapped address. The forwarding check tracks which
registers hold the packet, starting with the block parameter. A copy reads
from that context before adding its destination. A final variable jump must
read from the resulting context. The typed body returns exactly the checked
jump target and incoming packet in every lawful monad. The simulation preserves
every terminating `Part` result, and the executable linker combines the
certificates, including at handoff blocks.

Against direct wiring, `CopyChain.check` follows each chain of typed forwarding
bodies for at most the number of private blocks. A terminating chain cannot
revisit a private label, so that bound finds its unique terminal port.
`CopyChain.certificate` maps each private block to its computed port and checks
the wire's routing at each input. With a common pair-lawful `Part` model, the
check is complete for refinement when every private block reaches a public
port through typed forwarding bodies, including blocks unused by the inputs.

For a table of typed forwarders, a failed terminal search at an input implies
`Part.none` there. The older one-way simulation may still certify inclusion
from a cycle into a wire, since the cycle contributes no terminating result.
The total traversal also rejects cycles in unused blocks, even when their
absence from all input paths makes them observationally invisible. The
[regressions](../../../Silmaril/Proofs/SSA/LambdaRTL/CFG/Cyclic/Link/Simulation/Regression.lean)
exercise a linked multi-block chain and both reachable and unused cycles.

`CopyChain.refinement?` decides the same comparison on the larger fragment in
which only private blocks reachable from the inputs must be typed forwarders.
It visits each private label at most once per input. A repeat witnesses a
reachable typed cycle and `Part.none`, including when all private labels have
been visited. A terminating path must match the wire's port, while any
reachable unsupported body yields `none` for the decision. Unused blocks can
contain cycles or unsupported bodies. The decision gives a proved semantic
verdict. `CopyChain.certificate` is the separate total-table API for obtaining a
label map usable with the linker.

`CopyChain.refinementBetween?` compares two entry-typed graphs with the same
external ports. A source cycle contributes no result and refines either
supported target outcome. A source return requires a target return at the same
port. Unsupported syntax reached on either side gives `none`. With a common
pair-lawful `Part` model, the verdict decides refinement for these graphs.
Using a wiring graph as the target gives the same verdict as `refinement?`.
The decision is exact for satisfaction by the compiled named SSA classes at
every input port and initial store in each pair-lawful `Part` model. When
compiling after primitive renaming, the same verdict applies by model reduct.

Entry outcomes compose through the executable linker. A left cycle ends the
scan in its own stage. A left return selects a right input through the matching
handoff port, and private diagnostics use the linked address of their stage.
The linked graph is entry-typed exactly when the left inputs are supported and
the right inputs are supported at the intermediate ports those inputs return.

[Packet field routing](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Link/Fields/Thms.lean)
checks named blocks that copy registers, build pairs, and destructure known
pairs. The interface uses one fixed width and the usual right-nested pairs
ending in unit. Each output slot selects an input slot, so blocks can permute
fields or discard a field by duplicating another. The executable traversal
composes these selections along the path and checks for repeats. Checked
cycles stay private and preserve packet shape even when the payload changes.

The verdict compares actual `Part` observations on packed inputs. Soundness
holds in every pair-lawful model. Completeness in a given model requires that
distinct field maps can be distinguished by some packed input. Pair-lawfulness
and two distinct field values suffice. Branches, primitive calls, and
destructuring opaque fields are outside the checker.

[Variable-width routing](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Link/Fields/Width/Thms.lean)
assigns widths to each port and private label. It checks that each
input agrees with its entry label, and checks each reachable jump at the
declared target width. Routes have type `Fin target → Fin source` and compose
at their common width. Linking requires the same width family at the left
exits and right inputs, which the handoff blocks preserve. The `Part`
observation theorem also applies to the compiled named SSA classes when
the designated register holds the packed input. Zero fields encode as unit,
and all routes to an empty packet agree without a field-separation premise.

`Width.packedSat` uses the existing compiled named SSA sentence sides and
pair-lawful `Part` models. The checker decides this restricted satisfaction in
a separating model. Primitive relabelling preserves the verdict, and packed
satisfaction after relabelling is satisfaction in the reduct. Both laws
allow noninjective renamings. For compatible intermediate widths, linking
preserves packed refinement when the source left stage is checked and thus
produces a packed input for the right stage. All-store satisfaction implies
packed satisfaction. The converse fails for a one-field block that normalizes
the tail of a raw pair, while a wire keeps it.

[Boolean packet control](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Link/Fields/Boolean/Thms.lean)
checks a block with one sum-case on a Boolean input field and a jump in the
selected arm. The model splits its Boolean tags to left and right with unit
payloads. The checker explores finite label/packet pairs over Boolean fields,
using the same width profiles and named SSA observation. A repeat of the full
state gives no terminating result. An unsupported instruction on a selected
path gives no verdict. The per-input theorem covers supported packets and the
whole-interface decision enumerates every Boolean packet at each input port.

Names (`Nameless.Thms`, `LocallyNameless.Thms`, `Nameless.Institution.Thms`):
`Region.eval_toDB` (adequacy), `DB.Region.toDB_ofDB` (round trip),
`Region.alphaEq_ofDB_toDB`, `Region.evalSSA_eq_of_alphaEq`, `Region.close_toLN`
(`close ∘ toLN = toDB`), `Region.alphaEq_iff_toLN_eq`, `Region.evalObs_rename`
(register renaming), and `ofDB_toDB_quot`/`toDB_ofDB_quot` (the comorphisms are
mutually inverse on sentences modulo semantic equivalence).

Flat CFG (`CFG.Thms`): `run_flatten`
(`(flatten r).run m σ = (fun e => (inl e.1, e.2)) <$> r.evalRTL m σ`),
`run_eq_toRegion`, `run_relabel`, and validator soundness `run_of_validate` in every
model and lawful monad.

λRTL to `Lir` (`Machine.LambdaRTLLir.Sim.Thms`): `prefix_sim` (the lowered
operations and the λRTL prefix fail or succeed together, keeping the store and
frame in agreement); `behaves_straight_iff` and `lowerStraight_behaves_iff`
(straight-line code: `Behaves p s b ↔ b = expect (k.evalObs cmodel σ) s.mem`, in
both directions), with `straight_returned_iff` and `straight_stuck_iff`;
`behaves_cond_iff` (one conditional lowered to `branch c 1 2` and two returning
blocks); the `|x - y|` example `absDiffProg_behaves`, with the `Lir` run
evaluated by `decide`.

Machine RTL (`Machine.RTL.Thms`, `Machine.OfLambdaSSA.Thms`):
`toLambdaSSA_eval_iff` (SSA-form RTL to λSSA preserves finite outcomes exactly,
assuming the call oracle matches the signatures), `ofLambdaSSA_eval_iff` (the
converse compiler is correct on the RTL fragment `RootFits`),
`pairExample_differs` and `aliasRegion_not_compiles` (what the fragment excludes).

Let-family institutions (`Silmaril.SSA.Isotope.Institution.Thms`):
equational institutions `Silmaril.Isotope.Institution.{LetSeq,LetCase,LetIter}.inst`
with `entails_base_iff`/`entails_theory_iff` (semantic consequence is derivable
equivalence); comorphisms `seqCaseCoHom`, `caseIterCoHom` with unconditional
borrowing (`seqCase_entails_iff_of_any`, `caseIter_entails_iff_of_any`);
`syntaxIsInitial` and `syntacticModelIsInitial` with completeness `semantic_iff`
(initiality among algebras of the equational presentation); `Refinement.eqToRef`
(`eqToRef_modelExpansive`); observational institutions with the compilations
`Observational.caseIter`, `Observational.iterSSA` and the isomorphism
`Observational.iterSSAIso` in `CoIns` between let-iter and single-exit λSSA modulo
observational equivalence.

### Lower parallel observation institutions

Import `Silmaril.SSA.Isotope.Institution.Parallel.Inclusions.Thms` for
`Silmaril.Isotope.LetPar.observation`, `Silmaril.Isotope.LetParCase.observation`
and their comparison theorems. Each institution has the existing `InstrSig`
category of instruction alphabets over fixed type and effect universes. An arrow
preserves the exact source, target and effect of each opcode, so it preserves
the chosen purity judgment as well. Both free and bound contexts retain their
types. The value interpretation and its product, unit and, where available,
coproduct and empty equivalences are fixed throughout.

Sentences carry two particular native `Parallel.Derivation` witnesses in a
common scope and result type. The interpreter evaluates these witnesses with
the supplied `ParOp`. Satisfaction compares full computations at every
environment. Reusing an endpoint's denotation with a different witness of
the same term and type requires a separate agreement proof.

A model has a lawful monad, a typed primitive interpreter and an explicit
parallel operation. Strict model arrows preserve monadic operations,
parallel pairing and primitive evaluation. Signature reducts restrict primitive
evaluation and retain the action of these arrows on computations.
`denote_mapInstr` and `denote_hom` are the corresponding interpreter squares.

`LetPar.mapInstr_equiv` and `LetParCase.mapInstr_equiv` take a derivable
native `Equiv` equation to a derivable equation between its relabeled terms.
This includes the purity-guarded schemes.

The observation institutions accept an arbitrary supplied `ParOp`.
The parallel institution fixture in `tests/ssa/LetIterWeakTreeSoundness.lean`
derives a relabeled native swap and refutes its satisfaction in the ordered
writer model, where the two endpoints log
`[2, 7]` and `[7, 2]`. The same swap holds in the writer model whose
parallel operation orders the two branch logs by their first tag. The
fixture also shows that ordinary pairing keeps left-to-right order in
that model.

The restrictions transport specific witnesses in the same monad and
primitive interpretation.

| Inclusion | Witness transport used in satisfaction | Native syntactic equation preservation |
| --- | --- | --- |
| LetSeq → LetPar | `LetPar.derivation` on both endpoints, checked by `LetPar.denote_derivation` | `LetPar.embed_equiv` |
| LetCase → LetParCase | `LetParCase.derivation` on both endpoints, checked by `LetParCase.denote_derivation` | `LetParCase.embed_equiv` |
| LetPar → LetParCase | `LetParCase.ofLetParDerivation` on both endpoints, checked by `LetParCase.denote_ofLetParDerivation` | `LetParCase.ofLetPar_equiv` |

The syntactic preservation theorems apply to the native term-indexed
congruences. `LetParCase.ofLetParDerivation_mapInstr` checks that widening
and relabeling the same witness in either order yield heterogeneously equal
derivations. This is the endpoint compatibility in `letParCaseInclusion`,
the comorphism with identity signature and model maps.

LetIter denotational soundness (`Silmaril.Isotope.LetIter.ProofRelevant.Semantics`).
`sound` and `related_sound` preserve the denotations at the given proof-relevant
typing endpoints. `categorical_denote_eq` identifies the associated Kleisli arrow
pointwise with the direct semantics, and `categorical_sound` gives equality
of the arrows. For exact LetIter, `Bridge.toThesis_categorical_sound` transports
an equation to the thesis syntax at any free and bound contexts and applies
categorical soundness there. It assumes matching type formers, instruction
types and effects, and the thesis model laws and typing coherence. The existing
algebraic completeness theorem ranges over operation algebras of the presentation.

Exact categorical LetIter soundness has a model-interface obstruction.
`Silmaril.SSA.Isotope.LetIter.Counterexample.Thms` exhibits a strong Elgot
Freyd model admitted by the current interface in which closed let-η changes
the denotation. The model uses a writer effect in the structural unit and
tensor isomorphisms. The paper's Freyd interface instead takes the
computation unit and tensor as Cartesian structure in the pure wide
subcategory. [The Denotational Semantics of SSA, Definition 5.3](https://arxiv.org/abs/2411.09347)

The [ordered parallel composition guide](../../projects/logic/letpariter-ordered-freyd.md) describes the extra
Freyd model laws for independent branches sharing a LetIter context.
It records the Lean interchange lemmas and the concrete Brookes boundary.

λSSA categorical semantics (`Silmaril.Isotope.LambdaSSA.Semantics.Categorical`).
`denote_spec` and `denoteRegion_spec` witness the expression and region graphs
at every exactly typed input. Expression models are distributive Freyd
categories. Region models additionally provide strong Elgot iteration.
Variable contexts are products and exit contexts are finite coproducts. A CFG
with zero local labels denotes its entry. A nonempty CFG dispatches a finite
family of possibly differently typed local labels, with outward jumps on the
left and local iteration on the right. `Denotes.eq_denote` and
`RegionDenotes.eq_denote` require separate typing coherence hypotheses.
`Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Thms` proves categorical soundness
for empty-CFG elimination and constructor-valued entry branches. Soundness
for the full rewrite theory and its syntactic initial model remain open.
[Ghalayini and Krishnaswami, *The Denotational Semantics of SSA*, §5](https://arxiv.org/abs/2411.09347)

The [categorical reflection verdict](ssa-categorical-reflection.md) gives the
typed witnesses for the default LambdaSSA and LetIter equations and the scope
of the repaired LetIter completeness theorem.

λSSA Kleisli agreement (`Silmaril.SSA.Isotope.LambdaSSA.Kleisli.Thms`).
The direct monadic denotation threads a typed product of variable values
and returns a typed destination from the label context. The graph comparison
sends every monadic witness to a categorical witness at the matching
environment. `categoricalTermDenote_eq` and `categoricalRegionDenote_eq`
identify the chosen arrows under the corresponding coherence assumptions,
with the latter transporting typed exits along the finite-coproduct
equivalence. Region agreement includes nested CFGs in a lawful Elgot monad.

Subtyped λSSA (`Silmaril.SSA.Isotope.LambdaSSA.Subtyping.Categorical.Thms`).
`Subtyping.Exact.tm` and `Subtyping.Exact.region` embed exact typing into the
derivation-valued typing system. A subtyping step in an expression composes
with the value morphism of the supplied coercion. The structural graph gives
a unique arrow for each expression and region derivation. The nonempty
dispatcher is determined by its restrictions to the typed blocks. The
region semantics retains coercions in the entry and block expressions.
`Subtyping.Kleisli.Thms` proves agreement with the direct monadic denotation
for each fixed derivation. `LambdaSSA.Renaming.Thms` proves that monadic term
and region denotations commute with typed variable renaming in both typing
presentations.

Thesis ports (`Silmaril.SSA.Thesis.Thms`, `.Categorical.Thms`), for a signature
`S`: `Syn.isInitial : IsInitial (Syn S)` in `Alg S` and `Syn.denote_eq_iff_eqv`
(λiter; λcase analogues `Syn.denote_eq_iff_equiv`); `Alg.ofCategorical` and
`Categorical.uniqueHomCategorical` (the unique algebra morphism from syntax into a
strong Elgot Freyd model computes the categorical denotation), conditional on the
coherence classes `TypingCoherent` and `LawfulModel`; `Alg.const_not_terminal`,
`Alg.constHom_ne_id`, `Alg.powReindex_ne_id`.

Thesis Kleisli model (`Silmaril.SSA.Thesis.Kleisli.Thms`), for a lawful Elgot monad
`m` with a monadic instruction model: `kleisli_typingCoherent` and
`kleisli_lawfulModel` (the instances the categorical initiality assumed), and
`uniqueHomKleisli`/`kleisli_initial` (exactly one algebra morphism from `Syn S`
into the Kleisli model, computing the denotation); `uniqueHomKleisliPart` at `Part`.

Thesis syntactic category (`Silmaril.SSA.Thesis.SyntacticCategory.Thms`).
`Syn.SynCat S` has the signature's types as objects and one-variable
terms modulo `Eqv` as arrows. The empty type is initial and, with binary
coproducts, gives finite coproducts. `elgotCategory` packages fixpoint,
naturality and codiagonal for the syntactic iteration. `iterate_uniformity`
holds along arrows with a syntactically pure representative.
`Silmaril.SSA.Thesis.SyntacticCategory.Values.Thms` constructs the Cartesian
value category on those arrows and proves that its inclusion into the
computation category preserves finite coproducts. Premonoidal computation
structure, Freyd strength, and categorical model initiality remain open.

Quantitative refinement (`Silmaril.SSA.Isotope.Refinement.Thms`, namespace
`Silmaril.Isotope.Refinement`): `Models.syntaxIsInitial`, `Models.fold_unique`,
`Models.syntacticModelIsInitial`, `Models.orderedSyntacticModelIsInitial`,
completeness `Models.{refinement,mutual_refinement,equation}_iff_all_models`,
`RewriteSystem.generatedTheory_{renaming,substitution}`, the contextual categories
`Theory.{refinement,equational}Functor`, and the categorical interpretation
`Models.Denotation.denote{Seq,Case,Iter}` with `fold_unique`.

The quantitative categorical results use the free types `Ty α` and a fixed
instruction signature. Their objects are sequential ordered symmetric
premonoidal models, distributive branching models, and iterative models with
strong directed Conway iteration, respectively. Morphisms preserve the chosen
structure strictly.

- `Models.Denotation.{seq,case,iter}WitnessCoherent` and
  `{seq,case,iter}_validates_refines` give typing witness coherence and
  soundness for every quantitative context. The iterative result covers
  effectful directed uniformity.
- `Models.Interpretation.free{Seq,Case,Iter}ModelIsInitial` gives the free
  native singleton-term quotient's initiality. `{seq,case,iter}IsInitial`
  gives initiality for a formed `RewriteSystem` closed under quantitative
  renaming and native pure substitution. The initiality categories place
  homs in the instruction universe.
- `Models.Interpretation.{seq,case,iter}_{refines,equates}_iff_models` gives
  completeness for terms with one input `Syntactic.input A`. The native
  presented models validate their rewrite systems in arbitrary contexts.

These declarations correspond to the quantitative refinement development at
source revision `cc9b669ac91832336c04eac000dbc9cf34913bd9`, under
`Models/Denotation`, `Models/Syntactic` and `Models/Interpretation`.
The λSSA categorical semantics above treats the general multi-exit region
judgment, whose codomain is a finite coproduct of exit types.

Bridge (`Silmaril.SSA.Isotope.Bridge.Thms`), under the explicit compatibility
hypotheses `TypeCompat`, `InstrCompat`, `EffCompat` (each discharged by `rfl` for
the canonical instances): `hasType_iff`, `pure_iff`, `coreAxiom_iff` (the same 19
axiom schemes), `equiv_iff` (in every free context), and `semantic_iff_semantic`
(closed terms: validity in every Isotope equational model iff validity in every
thesis algebra).

### Structured acyclic λSSA and LetCase

[`Silmaril.SSA.Isotope.Bridge.Acyclic.Thms`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Thms.lean)
compares exact, single-exit λSSA with LetCase over the same typed instruction
alphabet. It admits open positional contexts, nested cases and nested joins.
Each join has one local label. Its entry transfers to that label, and the
continuation receives the passed payload and the context captured at the join.
The continuation cannot jump back to its own label.

- `Code.toSSA_hasType` checks the embedding in the existing λSSA syntax.
  `Code.toLetCase` replaces a join by one let. `Code.ofLetCase` reifies
  LetCase and `Code.toLetCase_ofLetCase` recovers its exact derivation.
  In the other direction `Code.eval_roundtrip_iff` gives equivalence of finite
  observations, since reification may change the placement of SSA binders.
- `Code.eval_iff_denote` is the finite-outcome square. At matching inputs, an SSA
  execution to the requested external label with a given payload and final state
  exists exactly when that outcome belongs to the translated LetCase
  `StateT σ SetM` denotation. Primitive instructions must agree on finite
  outcomes at typed inputs. `Code.denote_ofLetSeq` composes the same translation
  with the existing LetSeq inclusion in any shared typed monadic model.
  The [branch/join regression](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Examples/Thms.lean)
  checks both tags, the captured value and the order of their effects.
- The square gives preservation and reflection of finite outcomes for this
  observation class. Equational completeness is a separate result relative to
  the operation algebras in
  [`Isotope.Institution.Thms`](../../../Silmaril/SSA/Isotope/Institution/Thms.lean)
  and to the thesis λcase [`Alg S`](../../../Silmaril/SSA/Thesis/Thms.lean).
  The [quantitative categorical results](../../../Silmaril/SSA/Isotope/Refinement/Models/Initiality/Thms.lean)
  concern the quantitative syntax at a fixed signature, with completeness for
  singleton-input judgments.
- `denote_underBinder` proves that weakening a continuation drops the arm's
  payload and retains its newly bound result. `denote_bindLetCase` then
  validates the exact [`bindLetCase` equation](../../../Silmaril/Raw/SSA/Isotope/LetCase/LocallyNameless/Equiv.lean#L172)
  in the distributive Freyd model. It uses centrality of
  `J.map (duplicate E) ≫ (tensorIso E E).inv` at the original environment
  `E`, because the bind retains that environment across effectful branches.
  The LetCase law uses distributive Freyd structure and this local condition.
  A shared tensor comparison supplies centrality by
  `denote_bindLetCase_of_sharedTensor`. Agreement of independently chosen
  typing derivations uses the separate `TypingCoherent` hypothesis.
  [Exact LetCase denotation and laws](../../../Silmaril/SSA/Isotope/LetCase/Categorical/Thms.lean)
- `Code.denote_toSSA` relates the compiled LetCase arrow to the existing
  categorical denotation of `Code.toSSA`, with a map of environments on
  input and the selected label injection on output. The latter semantics uses
  strong Elgot iteration, so the proof unfolds the one-block dispatcher and
  shows that the block immediately exits it. This comparison uses a central
  unit and region typing coherence. With the same local diagonal condition
  as LetCase, `Code.denote_toSSA_distributeJoin` proves equality of the
  original and rewritten λSSA regions.
  [Categorical comparison](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Categorical/Realization/Thms.lean)
- The [central-unit Freyd counterexample](../../../Silmaril/SSA/Isotope/LetIter/Counterexample/Diagonal/Thms.lean)
  shows that a central unit alone can fail to centralize the transported
  diagonal in a plain Freyd category. The checked shared-tensor hypothesis
  gives a sufficient condition in the distributive setting.

### Exact equations and signature change

- `Code.toLetCase_mapSignature` and `Code.ofLetCase_mapSignature` commute
  with primitive and type translation, including the exact derivations.
  `Code.toSSA_mapSignature` identifies the resulting positional code with
  the existing λSSA instruction map. These statements use preservation of
  unit, products, sums and the empty type. [Typed signature change](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Signature/Thms.lean)
- The existing [LetCase institution](../../../Silmaril/Raw/SSA/Isotope/Institution/LetCase.lean#L61)
  has exact equation sentences and operation-algebra models over
  `InstrSig τ ε`. Its primitive maps fix types and effects.
  `reify_mapSentence` commutes with its actual sentence map in positional
  syntax. Reification into positional code is independent of the typing
  derivation. The more general type-changing `SignatureMap` acts on syntax
  and contexts outside that fixed-type signature category.
  [Signature category](../../../Silmaril/Raw/SSA/Isotope/Institution/InstrSig.lean)
- For small signatures and an empty named context, `reifyCorridor` sends
  LetCase equations to the exact structured SSA room at each signature.
  The model functor goes back from the discrete class of
  `CoherentRegionModel` objects to LetCase operation algebras. The class
  uses a fixed strong Elgot Freyd category with central unit and locally
  small arrows, with interpretations satisfying region typing coherence.
  `sat_compile_iff` and `sat_reify_iff` give satisfaction in both directions
  under this reduct. `denote_eq_of_sameTerm` gives agreement for independently
  chosen exact derivations in this class.
  [Exact equation comparison](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Institution/Thms.lean)
- `ssaInst` extends these rooms to the primitive signature category.
  `mapEquation` preserves the actual typed operand derivations chosen by
  the LetCase algebra fold. The model reduct restricts primitive arrows
  and transports their domains and codomains along the signature map's
  type equalities. Relabelling the region denotation witnesses transfers
  typing coherence from the target model. Both maps preserve identity
  and composition, and `ssaSat_map_iff` gives satisfaction invariance.
  `reifyComorphism` bundles reification and the LetCase algebra reduct
  over the identity signature functor on the stated coherent model class.
  [Exact institution and comorphism](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Institution/Functor/Thms.lean)
- For type-changing `SignatureMap`s, `pullbackTypes` and
  `pullbackInstructions` reuse the target's chosen type-former isomorphisms
  and primitive arrows with equality transport. They preserve identity and
  composition. The value context tensor and finite coproduct of exits agree
  with the target interpretations of the mapped contexts.
  `RegionWitnessPullback` is equivalent to source typing coherence
  together with preservation of the selected region denotations.
  [Dependent model pullback](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Institution/Pullback/Thms.lean)
- `mapTermWitness` and `mapRegionWitness` prove forward relabelling for
  the existing relational semantics. For a nonempty CFG the proof transports
  the entry and block witnesses, preserves the two finite-label routing
  arrows, and checks each summand restriction of the transported collective
  arrow. This supplies `RegionWitnessPullback` in every supported coherent
  target, including non-thin computation categories. The Maybe Kleisli
  case-and-join probe identifies two distinct source payload types.
  [Witness transport](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Institution/Pullback/Witness/Thms.lean) ·
  [Case-and-join probe](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Examples/TypeChange/Thms.lean)
- `TypeSignature` bundles primitive signatures with their type and effect
  universes. Its maps preserve the full type syntax. `ssaTypeInst` extends
  `ssaSignatureCorridor` to this category. Its sentence laws retain the exact
  derivations, with context and result transports justified explicitly.
  The probe exercises a composite between three type universes.
  [Exact SSA institution](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Institution/TypeChange/Thms.lean)
- `letCaseTypeInst` uses the existing presentations and operation-algebra
  reduct. Its initial-algebra fold agrees with `mapCaseSignature`, and the
  algebra of a coherent SSA pullback is exactly the LetCase reduct.
  `typeReifyComorphism` bundles the natural satisfaction comparison.
  On the included primitive maps, both signature actions and the
  reification components agree with the fixed-type comorphism.
  The comparison uses forward transport of source witnesses.
  [Type-changing comorphism](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Institution/TypeChange/Comparison/Thms.lean)
- Given a chosen distributive Freyd interpretation of the types, the
  exact LetCase arrow carriers determine where to read back each primitive
  arrow. The algebra has that Freyd presentation exactly when all its
  operations agree with the readback interpretation. This already
  interprets single-exit acyclic code on the SSA context and exit objects.
  For expansion into the existing SSA room, the ambient computation
  category needs strong Elgot iteration on the same distributive structure
  and central unit. The recovered interpretation must also satisfy
  `RegionTypingCoherent`, which requires two region denotation witnesses
  at the same typing to yield equal arrows. With these data, the selected
  SSA denotation agrees with the iteration-free interpretation, and the
  expansion preserves exact satisfaction. Reification reflects equational
  consequence on the class of algebras in the image of the reduct.
  [Expansion criterion and section](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Institution/Expansion/Thms.lean)
- A validated LetCase algebra carries this presentation and coherence on
  chosen types. Its reduct uses the existing LetCase operation map, with
  carriers identified by the dependent type pullback. Primitive readback
  after reduct gives exactly the restricted instruction model. Expanding
  the reduced algebra therefore gives the same coherent SSA model as
  expanding first and applying the witnessed SSA pullback.
  [Object-level expansion square](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Institution/Expansion/TypeChange/Thms.lean)
- The validated LetCase institution keeps the original exact equations,
  with equality arrows between models carrying a chosen presentation.
  Expansion and validation are inverse model functors onto the entire
  discrete coherent SSA room. Forgetting the chosen presentation has
  the same object image as the original SSA reduct. The algebra arrows
  it carries are exactly the transports along equalities of validated
  models. Reification and compilation are natural over the type-changing
  signature category and preserve satisfaction. Compiling a reified
  equation gives the original LetCase equation. Reifying a compiled SSA
  equation can change the structured code while preserving truth in every
  coherent model. Its fixed points are exactly the reified sentences.
  Equational consequence agrees on the validated class.
  [Validated institutional retraction](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Institution/Expansion/Institution/Thms.lean)
- The retraction becomes an institution isomorphism when each sentence
  is taken up to agreement on satisfaction in every model of its room.
  Signature maps respect this relation by evaluating each mapped sentence
  in the target model's reduct. Compilation and reification are inverse
  on the quotient classes, and their discrete model functors are the same
  inverse pair as before. The checked straight-line let and its reified
  join have distinct exact code and the same semantic class, including
  after the composite signature change. Completeness of a syntactic
  rewrite theory still requires deriving equivalence from this model-wise
  agreement.
  [Semantic quotient isomorphism](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Institution/Expansion/Institution/Quotient/Thms.lean) ·
  [Let-to-join regression](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Examples/TypeChange/Thms.lean)
- The two-exit comparison uses native positional regions with exits
  `[A, B]`. Its structured fragment has left and right branches, case
  trees, and the acyclic binary dispatcher for existing single-exit code.
  Encoding uses `A ⊕ B` and the decoder dispatches to the original labels.
  An isomorphism identifies the two native label summands with the
  singleton carrying that coproduct. The actual positional denotations
  commute with these maps, so the exact compiled LetCase equation and
  the native two-exit equation have the same satisfaction in each
  coherent model. The typed equation translation and native satisfaction
  both commute with type-changing reduct, even if it identifies the two
  payload types. Every existing validated algebra expands on this
  fragment with the same coherence and central-unit assumptions.
  The joined guarded finite-interface comparison treats a separate
  quotient and model interface.
  [Native encoding](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/TwoExit/Categorical/Thms.lean) ·
  [Two-exit satisfaction and signature squares](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/TwoExit/Institution/Thms.lean) ·
  [Joined guarded comparison](https://github.com/hiloopai/silmaril-lean/pull/3532)
- The native structured fragment extends to every finite ordered label list.
  Its branches select an index, case trees share the outward interface, and
  single-entry joins bind one local payload with a continuation that cannot
  jump back to that label. Encoding uses the existing right-associated sum
  ending in the empty type. At nonempty interfaces, the acyclic decoder
  dispatches to the original labels and uses an abort expression only on
  the impossible empty summand. Both round trips preserve the corresponding
  arrows in coherent models with central unit. The empty interface is
  uninhabited by this structured syntax because every path must have an
  outward branch. The binary embedding retains the exact native regions
  and their arrows. The three-label probe retains all positions when their
  types collapse and checks composite signature change.
  The finite-exit institution evaluates its sentences using native
  positional denotation and compares to validated LetCase by a
  comorphism. This construction covers the stated structured region
  forms at arbitrary finite interfaces.
  [Finite-exit typing](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FiniteExit/Thms.lean) ·
  [Categorical round trips](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FiniteExit/Categorical/Thms.lean) ·
  [Native institution](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FiniteExit/Institution/Thms.lean)
- A positional table uses the existing typed jump and case blocks. Every
  block reads its own payload, and the entry can evaluate an arbitrary
  exact operand in its surrounding context. The executable checker uses
  successive sink removal on the local targets of **all** blocks. It accepts
  exactly when the local graph has no directed cycle, including cycles
  unreachable from the entry. The removal rounds rank the original
  labels, so even backward numeric edges can be unfolded. The actual
  native positional arrow is preserved at the original ordered exits.
  The checked LetCase translation uses the existing context comparison
  and exit decoder. The diamond regression exercises two incoming paths
  to one shared classifier and two outward positions, with the selected
  arm running before that classifier. Unfolding can duplicate shared
  block code. The fragment covers one CFG table of payload-only blocks.
  [Checker and lowering](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Defs.lean) ·
  [Cycle criterion](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Thms.lean) ·
  [Denotation](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Categorical/Thms.lean) ·
  [Diamond and cycle regressions](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Regression.lean)
- Ranked positional blocks can read the shared typed ambient context as
  well as their newest packet. The checker still uses all local targets.
  The structured lowering projects away intervening packet binders while
  preserving the shared values and the current packet. The native proof
  unfolds the contextual dispatcher once at each ranked block. It retains
  the ambient context through the current computation and then runs the
  selected continuation. This gives the same native arrow at the ordered
  exits in coherent strong Elgot Freyd models with central unit. Primitive
  arrows may have ordered effects. A backward-numbered diamond reads a
  shared bias in both arms and again at their common successor. Its
  state-trace examples record the entry, classifier, selected arm and
  shared computation in order.
  [Captured tables](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Defs.lean) ·
  [Denotation square](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Categorical/Thms.lean) ·
  [Diamond trace](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Regression.lean)
- Every successful captured lowering produces a LetCase term in a typed
  grammar of an entry binder, jumps, cases and indexed outward returns.
  A witness for this grammar allows reverse compilation of the actual term
  to a typed positional table that passes the same global rank checker.
  Lowering the rebuilt table returns the exact LetCase term. The native
  round trip preserves the arrow at the original ordered exits for any
  ambient context and primitive interpretation under the captured model
  assumptions. Numbering the grammar tree can duplicate shared blocks.
  The reverse compiler requires a grammar witness, which the successful
  forward lowering supplies.
  [Grammar and certification](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Reverse/Thms.lean) ·
  [Ordered-exit round trip](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Reverse/Categorical/Thms.lean) ·
  [Three-exit state traces](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Reverse/Regression.lean)
- The ranked captured and witnessed LetCase equations use the existing
  ordered finite-exit interface and discrete coherent and validated models.
  Their forward comparison commutes with signature changes on actual typed
  LetCase equations, including when two exit types map to the same type.
  Either order of reverse compilation and relabelling gives the same exact
  structured finite-exit lowering and the same native satisfaction.
  Numbering and reading are inverse on classes of equations that hold in
  the same models. A shared successor can be duplicated in the native
  round trip, and the quotient establishes model-wise equivalence for this
  grammar. Syntactic rewrite completeness is a separate question.
  [Signature and satisfaction squares](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Institution/Thms.lean) ·
  [Institution isomorphism](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Institution/Semantic/Thms.lean) ·
  [Shared successor and type collision](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Institution/Semantic/Regression.lean)
- Native rewrite reflection for the witnessed LetCase grammar fails at
  effectful empty elimination. At a signature with effectful primitives
  from unit to empty, direct abort and binding the empty result before
  aborting give a witnessed equation valid in every validated model.
  Let-η with a central unit, followed by the empty eliminator, forces
  this equality already in distributive Freyd interpretations. A pure
  case decoder removes the captured entry and first-exit tag using
  native rewrites, so a derivation would contradict the checked
  empty-sequencing independence proof. The native term model rejects
  the witnessed equation and cannot have the required Freyd presentation.
  The witness uses only outward position zero and allows any tail of the
  ordered exit interface.
  [Witness and model obstruction](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Institution/Rewrite/Thms.lean) ·
  [Existing independence proof](../../../Silmaril/SSA/Isotope/LetIter/Categorical/Empty/Thms.lean)
- The opt-in empty-sequencing repair `AbortEquiv false` is complete for
  exact LetCase over `Ty α` at every primitive signature and every bound
  context (`Stop.abortEquiv_iff_valid_general`). Argument and reply types are
  arbitrary, so replies may contain atoms or be empty. The free context is
  empty and every primitive is effectful. The model class is the compatible
  distributive Freyd class `Reply.Valid` of the native finite-interface
  reflection (`Structural.Finite.equiv_iff_valid`), which covers only inhabited
  interfaces and native `Equiv false`.
  - Atoms are kept as typed bound variables. A request's continuation is
    split by the outer shape of the reply: a sum chooses a branch, a product
    combines, unit has no atoms, empty has no shape, and an atom is one fresh
    slot. `Stop.Shape.extend` appends a shape's atom slots, and
    `Stop.Shape.symbol` reads its value from them. `Stop.normalize` replays a
    term to a symbolic return, or to a request with a head for every reply
    shape. Empty elimination is sequenced after its scrutinee first. A request
    with an empty reply keeps its operation and typed body; no reply is
    assumed, and its continuation has a single class (`Stop.empty_continuation`).
  - `Stop.abortEquiv_shape_ext` recovers repaired equality at a slot of any
    type from equality at every shape. For a product whose components both
    contain atoms, the left component is bound again as the newest slot after
    the right one is decomposed, and its old slot stays unused.
  - The separating model records completed exchanges in order and also reports
    each request as pending. Atoms denote natural numbers. It lives in `Type`,
    so it belongs to the locally small class (`Stop.prun_of_valid`). In an
    environment where distinct atom slots carry distinct numbers, evaluation of
    symbolic values is injective. Each reply shape is tested with numbers
    above all earlier ones. At an atomic context the canonical environment
    therefore separates (`Stop.abortEquiv_iff_prun_of_atomic`).
  - Every other context is reduced to atomic ones, by induction on the number
    of slots that are not atoms. Such a slot is moved to the newest position by
    an exact typed exchange with a checked inverse. Shape extensionality then
    replaces it by the atoms of each shape. Runs of the separator follow the
    exchange and the shape opening by reading environments back
    (`Stop.abortEquiv_iff_prun_general`). The layered statements of the
    previous slices remain as corollaries.
  - `Stop.valid_iff_letIter` identifies `Reply.Valid` with repaired LetIter
    equality of the embedded terms, at every signature. Completeness is
    therefore exactly conservativity of repaired LetIter over repaired LetCase,
    and `Stop.abortEquiv_of_letIter_general` proves it with the empty free
    context.
  - Examples: `Example.halt_ne` separates two halting requests, and
    `halt_sequenced` and `halt_continuation` are the repaired equations at such
    a request. `Example.use_ne` separates two atom variables of the same sort.
    `Example.consume_ne` separates consuming a fresh reply atom from consuming
    the input atom. `Example.consume_components_ne` separates the two atoms of
    a pair slot, in a context that is not layered.

  Native `Equiv false` stays incomplete here (`Reply.EmptyBoundary`).
  Declared-pure primitives are covered below only when they return unit.
  [Repaired reflection](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/Thms.lean) ·
  [Examples](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/Example/Thms.lean)
- Declared-pure primitives that return unit, at the empty free context. The
  setting is any effect type `ε` with `HasEff Φ ε` and any purity test `pe`.
  `Stop.Pure.PureUnit pe` requires every `f` with `IsPure pe f` to have result
  type unit. Arguments, effectful primitives and bound contexts are
  unrestricted. `Stop.Pure.ValidAt pe` is the unchanged repaired LetIter class
  `RepairedLocallySmallValidity pe` of the embedded derivations.
  `abortEquiv_iff_validAt` proves `AbortEquiv pe` equals it.
  - Natively, each declared-pure call `op f a` equals `let₁ a ()`
    (`erase_equiv`). The only purity premise used is `letBeta` on the call.
  - `pureModel pe` answers declared-pure unit calls with `pure ()`, with no
    request and no log entry. Every other call is a pending request, as in
    `pendingModel`. The model lies in the class (`prunP_of_validAt`) and
    agrees with `pendingModel` on terms without declared-pure calls
    (`prunP_eq_prun`).
  - Completeness erases both sides and applies the all-effectful reflection.
    It then transports the result with `abortEquiv_of_allTrue`: equations of
    the all-effectful signature hold at every purity test.
  - Declared-pure results other than unit are not covered. The class
    interprets them as pure arrows, which are functions in `Type`, and no
    separating interpretation is constructed. A declared-pure call from unit
    to empty has no `Type` interpretation, but needs none:
    `equiv_of_pure_unit_empty` makes every pair of typed terms natively equal.
  - In `Pure.Example`, `note` takes an atom and is declared pure, and `stop b`
    halts. Noting the atom is natively `()` (`note_abortEquiv`), and the model
    answers it with `pure ()` (`prunP_note`). `halt_not_validAt` still
    separates the two halting requests.
  [Pure-unit reflection](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/Pure/Thms.lean) ·
  [Pure note example](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/Pure/Example/Thms.lean)
- Declared-pure primitives that return atoms, at the empty free context and an
  atomic bound context. `Stop.PureAtom.PureAtomic pe` requires every
  declared-pure result to be an atom; arguments may have any type. Validity
  is still the unchanged `Stop.Pure.ValidAt pe`.
  - `Free` is the free value algebra: constructor trees whose atom leaves are
    input variables or nodes `app f x`, one for each declared-pure call, with
    a symbolic argument. `normal_form` proves natively, by `Equiv pe`, that
    every pure term equals such a value. Duplicated and discarded pure calls
    replay by `letBeta`.
  - In the code model, atoms are codes. Input slots are `Code.input i`, and a
    declared-pure call answers at once with `Code.app f (encode x)`. It is
    neither pending nor logged (`crun_free`). Every other call is a pending
    request. The model lies in the class (`crun_of_validAt`), and at the
    canonical inputs codes determine symbolic values (`eval_injective`).
  - Separation: `validAt_free_iff` shows two symbolic values are valid-equal
    exactly when they are equal. Hence `equiv_iff_validAt`: on pure terms,
    validity is the historic native equality.
    - Pure results are observed by effectful consumers:
      `validAt_request_iff` shows an effectful request with two pure
      arguments is valid-equal exactly when the arguments are natively
      equal.
  - Not covered: effectful requests followed by further pure computation in
    general, non-atomic bound contexts, and declared-pure results that are
    neither atoms nor unit. Request replies range over all codes, so a reply
    may equal an application code; this slice does not need them to be
    distinct.
  - In `PureAtom.Example`, `succ` and `join` are declared pure and `send` is a
    request. Binding `succ a` once and joining it with itself replays to
    `join (succ a) (succ a)`. Sending `succ a` differs from sending `a`, and
    `join` observes the order of its arguments.
  [Pure atom reflection](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/Thms.lean) ·
  [Pure atom example](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/Example/Thms.lean)
- Mixed continuations with declared-pure atom results, at the empty free
  context and an atomic bound context. Terms are arbitrary: a request's reply
  may feed declared-pure calls whose results later requests consume.
  `PureAtom.Mixed.abortEquiv_iff_validAt` proves `AbortEquiv pe` equals the
  unchanged `Stop.Pure.ValidAt pe` under `PureAtomic pe`.
  - `Mixed.normalize` replays every term natively to a head `PHead`. A head is
    a `Free` return, or an effectful request with a `Free` argument and one
    head per reply shape. Declared-pure calls become application nodes and
    are never requests.
  - `abortEquiv_of_crun` separates heads in the code model of `PureAtom`.
    - Inputs are `Code.input k` with distinct tags below a bound.
    - Each reply shape receives fresh input tags at and above that bound.
      These are distinct from the earlier inputs and, by constructor, from
      every application code.
    - Continuations are compared at those replies and reassembled by
      `shape_ext_at`, shape extensionality at any purity test. Its
      structural equations call no primitive and are transported from the
      all-effectful signature.
  - Not covered: non-atomic bound contexts, named free contexts, and
    declared-pure results other than atoms.
  - In `Mixed.Example`, `ask` replies with an atom, `succ` is declared pure
    and `send` consumes an atom.
    - Binding `succ` of the reply before sending it replays natively
      (`askBindSend_abortEquiv`).
    - Sending `succ` of the reply is separated from sending `succ` of the
      original input (`reply_ne_input`).
  [Mixed reflection](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/Mixed/Thms.lean) ·
  [Reply versus input](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/Mixed/Example/Thms.lean)
- Declared-pure atom results at every bound context, with the empty free
  context. `PureAtom.General.abortEquiv_iff_validAt` proves `AbortEquiv pe`
  equals `Stop.Pure.ValidAt pe` under `PureAtomic pe`. Atom-free or layered
  contexts are not required.
  - The proof follows the #6781 induction on the number of non-atom slots.
    It exchanges a non-atom slot to the newest position and splits it with
    `shape_ext_at`. It then reads the code-model environment back across the
    renaming and the shape opening (`crun_rename_pull`, `crun_open_pull`).
    Atomic contexts are the base case.
  - Named free contexts: `NamedValidAt pe` is the repaired named LetIter
    validity at `pe`, and `AmbientAt pe` compares `Stop.Named.closeTm`
    closings at `pe`. `namedValidAt_iff_ambientAt` proves they agree at every
    name type, free context and bound context. At the all-effectful test
    `false` they are the existing `NamedValid` and `Ambient`
    (`namedValidAt_false_iff`, `ambientAt_false_iff`).
  - In `General.Example`, the context holds one pair of atoms, so it is
    neither atomic nor layered. After splitting the pair and asking, sending
    `succ` of the reply is separated from sending `succ` of the second
    component (`reply_ne_second`).
  - Not covered: declared-pure results other than atoms, and combining them
    with unit results.
  [General reflection](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/General/Thms.lean) ·
  [Pair context](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/General/Example/Thms.lean)
- Declared-pure results generated from atoms, unit and products, with the
  empty free context. `PureAtom.PureProduct pe` covers the unit fragment
  (`pureProduct_of_unit`) and the atom fragment (`pureProduct_of_atomic`),
  and allows them to be mixed with product results.
  `Product.abortEquiv_iff_validAt` proves `AbortEquiv pe` equals the
  unchanged `Stop.Pure.ValidAt pe` at every bound context;
  `Product.namedValidAt_iff_ambientAt` is the named form.
  - An atom leaf of a declared-pure call is `Free.app f hf prod a p x`. It is
    tagged by the operator, the typed projection path `p : LeafPath` and the
    symbolic argument. Its term projects the call along `p` with nested
    `let₂`. Unit components carry no leaf. Atom results use the path `here`.
    The existing `PureAtom`, `Mixed` and `General` statements are unchanged;
    only their example values now pass the path.
  - Native replay: `pair_split` proves a pure product is the pair of its
    projections. `call_equiv` assembles a declared-pure call from its
    projected leaves, using letBeta on pure terms, unit eta, product eta and
    product beta.
  - The code model returns, deterministically and never as a request, the
    product whose atom at path `p` is `Code.app f (pathTag p x)`. Atom results
    keep the code `Code.app f x`.
  - Sum and empty pure results are not covered.
  - In `Product.Example`, `split : atom → atom × (unit × atom)` and
    `note : atom → unit` are declared pure in one signature.
    - Sending the first atom of `split a` is separated from sending its last
      atom (`leaf_ne`).
    - Noting an atom and discarding the unit result is erased natively
      (`note_erased`).
  [Product reflection](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/Product/Thms.lean) ·
  [Product and unit example](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/Product/Example/Thms.lean)
- Declared-pure sum results: separators and query reuse only, with no
  reflection yet. `PureAtom.PureSum pe` allows declared-pure results generated
  from atoms, unit, products and sums. A single interpretation of a pure call
  fixes one branch for every query, and fresh nondeterministic replies are
  not pure. The separators therefore form a family of branch oracles
  `o : Φ → Code Φ → Bool`.
  - In `oracleModel pe o`, a declared-pure call returns, deterministically
    and never as a request, a value built from the operator and the tagged
    argument code. Sum nodes follow `o`. Equal queries get equal answers.
    `Sum.orun_of_validAt` proves every oracle model is in the unchanged class
    at `pe`.
  - Native query reuse: `Sum.case_known` proves that inside the left branch
    of a case on a sum slot, the slot equals `inl` of the payload, and dually
    on the right. It is proved by splitting the slot on both sides,
    reducing, and using that the substitution is idempotent.
  - In `Sum.Example`, `test : atom → unit + unit` is declared pure.
    - Asking `test a` again in its own left branch is natively redundant
      (`twice_equiv`), and the runs agree in every oracle model
      (`twice_consistent`).
    - The `left` oracle runs the single query like its left branch and the
      `right` oracle like its right branch (`once_left`, `once_right`).
    - So the family, and no single oracle, separates the query from each
      branch (`once_ne_send`, `once_ne_halt`).
  - Not proved: reflection for sum results. That needs request normal forms
    in which pure sum queries become decision nodes, together with
    separation of distinct decision trees by the oracle family. The generic
    LetIter free model already gives validity as LetIter equality of the
    embedded terms. Completeness is therefore exactly conservativity of the
    LetCase-to-LetIter inclusion, which these separators would establish; no
    syntactic retraction from LetIter back to LetCase is available.
    Empty results are not covered.
  [Oracle separators and reuse](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/Sum/Thms.lean) ·
  [Repeated query](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/Sum/Example/Thms.lean)
- Finite Boolean pure query trees: a first fragment of sum reflection. A
  Boolean query is a pure term of type `unit + unit`. A raw tree
  (`PureAtom.Bool.QTree.raw`) cases on query terms and ends in leaves.
  - Natively, truth tables reflect at any purity test.
    - `bool_ext` is extensionality for one Boolean slot, via `shape_ext_at`.
    - `truth_table` extends it to `k` slots.
    - `tree_reflect` proves raw trees over pure queries are natively equal
      when their selected leaves agree under every assignment. The slot body
      evaluates to the selected leaf under literals, and the pure queries are
      substituted into the slots.
    - The equations `query_interchange`, `query_constant` and `query_repeat`
      are instances.
  - Assignments: distinct keys, i.e. pairs of operator and argument code, can
    be answered independently by one branch oracle (`realize`). Aliased keys
    cannot be answered differently (`not_realize_alias`).
  - End to end (`symTree_iff`): with `PureSum pe`, an atomic bound context,
    queries on symbolic constructor arguments with distinct keys at the
    canonical inputs, and symbolic-value leaves, validity of raw trees is
    native equality.
  - In `Bool.Example`, `test` is asked on two atoms.
    - The two test orders are natively equal (`swap_equiv`).
    - Branching on either key alone is separated (`first_ne_second`).
    - Aliased keys are rejected (`alias_rejected`).
  - Residual:
    - query arguments that depend on earlier answers;
    - leaves that make requests or further queries, whose per-assignment
      equality would need leaf reflection inside the oracle models;
    - sum results other than `unit + unit`, and general sum reflection.
  [Boolean query trees](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/Bool/Thms.lean) ·
  [Two queries](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/Bool/Example/Thms.lean)
- Boolean query trees with effectful leaves. A native leaf
  (`Bool.NativeLeaf`) calls no declared-pure primitive. It may perform
  requests and continue on their replies.
  - `Bool.leaf_reflect`: native terms whose runs agree in one oracle model, at
    the canonical inputs of an atomic context, are natively equal at `pe`.
    - Such a term runs identically in every oracle model and in the code
      model of the all-effectful signature (`orun_eq_crun_allTrue`).
    - There every call is a pending request, and replies get fresh input
      tags. The mixed reflection `PureAtom.Mixed.abortEquiv_of_crun` applies,
      and the result transports to `pe` by `Stop.Pure.abortEquiv_of_allTrue`.
    - No pure call is logged.
  - `Bool.leafTree_iff`: with `PureSum pe`, an atomic bound context, queries
    on symbolic constructor arguments with distinct keys, and native leaves,
    validity of raw trees is native equality. Each assignment is realized by
    one oracle, which is fixed for the whole run.
  - In `Bool.Native.Example`, the leaves send an atom, or ask for an atom and
    send the reply.
    - A redundant outer query with identical effectful subtrees is removed
      natively (`bothKeys_equiv`).
    - Swapping which branch makes the reply-dependent request is separated
      (`reply_ne_plain`).
  - Residual:
    - query keys whose arguments depend on earlier answers or replies;
    - leaves that call declared-pure primitives, which would need the leaf
      reflection at `pe` rather than at the all-effectful signature;
    - sum results other than `unit + unit`, and general sum reflection.
  [Effectful leaves](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/Bool/Native/Thms.lean) ·
  [Request leaves](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/Bool/Native/Example/Thms.lean)
- Adaptive Boolean queries. An adaptive program binds a pure Boolean answer
  and computes a later query's argument from it, as in
  `let b = test a in test (case b x y)`. A fixed-key tree, by contrast,
  already writes each node as a query on a fixed key.
  - `Bool.let_expand` (Shannon expansion): a let-bound pure Boolean query
    equals a case on the query, with the bound answer replaced by a literal in
    each branch. It follows from Boolean slot extensionality, case on a
    literal, and letBeta.
  - Under a literal, a dependent argument evaluates natively to a fixed
    symbolic key. Repeated expansion therefore replays an adaptive program to
    a fixed-key tree. Paths that reach the same key share one answer, merged
    by `tree_reflect`.
  - `Bool.replay_iff`: terms that natively replay to fixed-key trees with
    native leaves and distinct keys are valid-equal exactly when natively
    equal.
  - In `Bool.Adaptive.Example`, `adaptive` asks `b = test a`, then
    `test (if b then x else y)`, and on a negative answer `test x`.
    - It replays to a fixed-key tree on `test a`, `test x`, `test y`
      (`adaptive_replay`).
    - The key `test x`, reached twice on one path, keeps one answer
      (`shared_key`).
    - `adaptive_iff` and `adaptive_valid` follow.
  - The expansion of a concrete adaptive program is a checked proof per
    program; no generic adaptive-program syntax or compiler is given.
  - Residual: arguments depending on effectful replies; sum results other
    than `unit + unit`; and general sum reflection.
  [Adaptive queries](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/Bool/Adaptive/Thms.lean) ·
  [Switching argument](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/Bool/Adaptive/Example/Thms.lean)
- A cofactor compiler for an adaptive Boolean surface grammar. `Bool.AProg`
  programs have `h` typed Boolean history slots and the constructors:
  - `leaf`: a query-free native leaf;
  - `query f arg k`: a declared-pure Boolean primitive on an `AExpr` argument,
    i.e. a symbolic constructor or `sel j l r` selecting by a prior bit;
  - `branch j l r`: a case on a prior bit.

  `AProg.term` reads a program back as native `let₁` and `case` syntax.
  `AProg.compile` grounds each argument under the literal history and looks
  the key up in an explicit table. `AProg.Covered` states the lookup is exact
  on every path.
  - `Bool.decode`: under any covered literal history, the readback with the
    history substituted natively equals the compiled fixed-key tree. The proof
    is by induction on the program with `let_expand`, `case_lit` and pure
    typed substitution. It is uniform, and no per-program replay is supplied.
  - `Bool.replay` is the empty-history case, and `Bool.surface_iff` follows
    from `replay_iff` for distinct keys.
  - In `Bool.Surface.Example`, the adaptive program of the previous entry is
    written in the grammar as `switching`.
    - It compiles to the cofactored tree, with the repeated `test x` interned
      to one index (`switching_compile`, by `rfl`).
    - `staged` compiles to the merged tree.
    - Their native equality and validity follow from the generic replay
      (`switching_equiv_staged`, `switching_valid_staged`).
  - Limits:
    - the key table and coverage are explicit inputs rather than computed;
    - leaves depend on the history only through `branch`;
    - arguments depending on effectful replies, sums other than `unit + unit`,
      and general sum reflection are not covered.
  [Cofactor compiler](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/Bool/Surface/Thms.lean) ·
  [Compiled programs](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/Bool/Surface/Example/Thms.lean)
- Table-free completeness for the adaptive Boolean grammar.
  `Bool.surface_iff_auto` proves that, for `PureSum pe` and an atomic context,
  any two `AProg` programs are valid-equal exactly when natively equal. No
  key table or coverage hypothesis is supplied.
  - `keyTable P Q` is the list of reachable grounded keys of both programs
    (`AProg.keyList`) with duplicates removed. Repeated keys on one path,
    across paths or across programs share one entry. Coverage is proved from
    list membership (`covered_of_subset`).
  - `Bool.key_identity`: equal keys, meaning the same operator and argument
    code at the canonical inputs, are the same typed query. The proof
    substitutes the operator equality and uses injectivity of encoding, of
    symbolic evaluation and of `Free.ofSymbol`.
  - A top-level program with no reachable query is a leaf, and leaf
    reflection handles it.
  - Deduplication uses classical decidable equality on keys, so the table
    exists but is not an evaluator.
  - In `Bool.Auto.Example`:
    - the adaptive and staged programs are compared without a table
      (`switching_iff_staged`);
    - `twice` asks `test x` twice on one path and is natively and validly
      equal to `once` (`twice_valid_once`);
    - a query-free program is covered by `plain_iff`.
  - Grammar limits are unchanged: `sym`/`sel` arguments, leaves dependent on
    the history only through `branch`, and no dependence on effectful replies.
  [Table-free completeness](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/Bool/Auto/Thms.lean) ·
  [Duplicate and zero queries](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/Bool/Auto/Example/Thms.lean)
- Product-calling leaves in signatures with pure sums. `PureAtom.ProdCalls pe t`
  states that every declared-pure call in `t` has a product-generated result.
  It is a condition on the term; the signature may still declare pure sums
  (`PureSum pe`).
  - `oracleValue_prod`: at product-generated types, the branch-oracle answer
    equals the code-model answer at every depth. The oracle now threads its
    position tag outermost step first (`oracleTagged`), as `pathTag` does;
    before, the two agreed only at depth one. Boolean decisions are unchanged.
  - `abortEquiv_mono`: repaired equations transport along any inclusion of
    declared-pure primitives between two purity instances.
  - `prod_leaf_reflect`: product-calling terms whose runs agree in one oracle
    model, at the canonical inputs of an atomic context, are natively equal at
    `pe`.
    - Such a term runs exactly as in the code model of the restricted instance
      `restrictEff pe`, whose pure primitives are the product-result ones.
    - That instance satisfies the product condition for the whole signature,
      so the existing mixed reflection applies, and `abortEquiv_mono` brings
      its equations back.
    - No signature-wide product condition is assumed and no pure call is
      logged.
  - `Bool.prodTree_iff` lifts this to Boolean query trees with
    product-calling leaves.
  - In `ProdCalls.Example`, `test` (a pure Boolean query) and
    `split : atom → atom × atom` (pure) appear in one signature. It satisfies
    `PureSum` but not the product condition.
    - Leaves split an atom and send a component.
    - Exchanging them is separated (`swap_ne`).
    - A constant query is removed natively (`constant_equiv`).
  - Still not covered: leaves calling pure primitives with sum results, sum
    payloads, and queries depending on effectful replies.
  [Product-calling leaves](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/ProdCalls/Thms.lean) ·
  [Split leaves](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/ProdCalls/Example/Thms.lean)
- One declared-pure sum query with arbitrary payloads. Under `PureSum pe`,
  `SumPayload.sumCase_iff` covers a case on a declared-pure call returning
  `A + B` at a fixed symbolic argument. `SumPayload.letQuery_iff` covers a
  let-binding of any such call whose result is not product-generated. The
  continuations must satisfy `ProdCalls`, but `A` and `B` and the bound context
  are arbitrary. These are complete for repaired validity.
  - A choice model (`choiceModel pe ch`) answers such a call with
    `ch f (encode x)`, a function of the query, so it is admissible
    (`SumPayload.choice_pure`, `SumPayload.mrun_of_validAt`). Product-result
    pure calls keep their code-model answers, and pure calls are never
    logged.
  - Pinning the one query to any value of its result type is admissible.
    Validity therefore fixes each continuation at every payload and every
    environment, with no freshness or distinctness assumption on payloads.
  - On product-calling terms a choice model is the restricted code model.
    `SumPayload.branch_reflect` therefore reuses the mixed reflection at
    arbitrary bound contexts and `abortEquiv_mono`.
  - In `SumPayload.Example`, `find : atom → atom + unit` is pure and `send` is
    a request. Sending the found payload is separated from sending the input
    (`payload_ne_input`): a choice answers `find (input 0)` with
    `inl (input 1)`.
  - Still missing:
    - reflection when a continuation calls another declared-pure primitive
      with a non-product result (sequenced or nested sum queries, and Boolean
      query trees whose leaves consume payloads). This needs the pinned
      choices of several queries to be synchronised with a normal form for
      their native interchange.
    - query arguments that are not fixed symbolic values;
    - queries depending on effectful replies.
  [One sum query](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/SumPayload/Thms.lean) ·
  [Atom payload lookup](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/SumPayload/Example/Thms.lean)
- A finite list of fixed declared-pure queries with arbitrary payloads.
  `MultiQuery.queries_iff` covers `bindQueries q body`: bind each fixed query
  of the list `q` (operator and symbolic argument over `Δ`) by `let`, then run
  a `ProdCalls` body. Under `PureSum pe`, for pairwise distinct queries with
  non-product results bound in the same order on both sides, it is complete for
  repaired validity.
  - Separated reflection (`MultiQuery.reflect_separated`, from
    `MixedProofs.abortEquiv_of_crun_separated`): product-calling terms equal in
    some choice model at every environment whose atom slots carry pairwise
    distinct codes (`Separated`) are natively equal. The arbitrary-context
    mixed reflection needs only such environments: its canonical inputs are
    separated, and shape read-back along injective renamings preserves
    separation.
  - Simultaneous pinning (`MultiQuery.pinned_runs`): one admissible choice
    answers queries with pairwise distinct keys (operator and argument code)
    with arbitrary values. Equal keys get one answer.
  - Distinct symbolic queries may alias at some inputs, for example `find x`
    and `find y` when `x = y`. The proof only uses separated inputs, where
    distinct symbolic arguments have distinct codes.
  - Native equations for adjacent pure bindings: `MultiQuery.let_swap`
    exchanges independent bindings and `MultiQuery.let_dup` merges a
    repeated one. A list with repeated or reordered queries is rewritten
    with them by hand.
  - In `MultiQuery.Example`, `find : atom → atom + unit` is pure and `send` is
    a request, over atoms `x` and `y`. With `find x` then `find y`:
    - sending the two found payloads in either order is separated
      (`order_ne`);
    - sending one payload or the other is separated (`distinct_ne`);
    - the lookups commute natively (`swap_equiv`).
    With `find x` bound twice, either answer gives natively equal programs
    (`shared_equiv`).
  - Still missing:
    - an automatic normal form for lists with repeated or reordered queries;
    - query arguments that mention earlier answers (adaptive keys);
    - queries inside bodies or under case branches;
    - queries depending on effectful replies.
  [Query lists](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/MultiQuery/Thms.lean) ·
  [Two lookups](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/MultiQuery/Example/Thms.lean)
- Two programs binding different lists of fixed declared-pure queries.
  `QueryReplay.lists_iff` covers programs binding lists `q` and `q'`, which
  may differ in order, repeat queries, or contain queries the other lacks,
  each followed by a `ProdCalls` body. Under `PureSum pe` with non-product
  results, they are valid-equal exactly when natively equal.
  - `QueryReplay.bind_beta`: binding pure queries is natively the
    substitution `querySubst` of each answer by its query term, one
    `letBeta` per binding.
  - `QueryReplay.replay`: if `K (σ i) = q i`, binding `q` replays to binding
    `K` with the body renamed by the typed selection `selectSlots K σ`. Both
    sides reduce to the same substitution. This covers unused-binding
    removal, duplication and reordering without explicit swaps.
  - `QueryReplay.common_keys` deduplicates the two lists classically into a
    list of distinct queries. Both programs replay to it, validity transfers
    along the replays, and `MultiQuery.queries_iff` applies. No global
    non-aliasing of inputs is assumed.
  - In `QueryReplay.Example`, `find x, find y` is compared with
    `find y, find x, find x`:
    - `complete` instantiates `lists_iff` for these two lists;
    - `replay_AB` is a native replay that reads the second copy of `find x`;
    - `hetero_order_ne` separates the in-order and reversed sends across the
      two lists;
    - `unused_equiv` removes an unused binding of `find y`.
  - Still missing: adaptive keys that mention earlier answers, queries inside
    bodies or under case branches, and queries depending on effectful
    replies.
  [Query replay](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/QueryReplay/Thms.lean) ·
  [Reordered lookups](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/QueryReplay/Example/Thms.lean)
- Fixed queries keyed on the reply of a shared request.
  `ReplyQuery.request_lists_iff` covers two programs that share one
  effectful request head `let r = g(a)`, with symbolic argument `a` and an
  arbitrary reply. Each then binds its own list of fixed declared-pure
  queries with non-product results, whose arguments may use `r`, and runs a
  `ProdCalls` body. They are valid-equal exactly when natively equal.
  - `ChoiceRuns pe d e` says `d` and `e` have equal runs in every admissible
    choice model at every separated environment. Validity implies it
    (`ReplyQuery.choiceRuns_of_validAt`). `ReplyQuery.lists_reflect_runs`
    reflects fixed lists from `ChoiceRuns` alone.
  - `ReplyQuery.head_cancel`: from `ChoiceRuns` of the two request-headed
    programs, each model gives equal continuation runs in that same model at
    every reply. The choice is fixed for the whole run; no continuation
    validity is inferred from a single model. Separation is read back to the
    context before the request. The lemma iterates over several shared
    heads.
  - In `ReplyQuery.Example`, `ask : unit → atom` and `send` are requests and
    `find : atom → atom + unit` is pure.
    - `reply_ne_input` separates `ask(); find(r)` from `ask(); find(x)`, each
      followed by sending the found payload.
    - `complete` instantiates the theorem for `find` lists.
    - `complete_two_asks` cancels two shared `ask` heads.
  - Still missing:
    - requests after the first query;
    - different request heads on the two sides;
    - query arguments that mention earlier query answers;
    - queries inside bodies or under case branches.
  [Reply-keyed queries](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/ReplyQuery/Thms.lean) ·
  [Looking up a reply](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/ReplyQuery/Example/Thms.lean)
- One pure query on each side of a shared request. `Interleave.let_comm`
  commutes a pure binding natively past any term that does not use its
  answer, with the continuation's two newest slots exchanged. The term may be
  an effectful request.
  - `Interleave.interleave_normal` replays an interleaved program
    `x ← p; r ← g(a); y ← s; body` to its request-first form
    `r ← g(a); [p⁺, s]; body'`. The request argument is over `Δ`, and the
    late key may use `r` but not `x`.
  - `Interleave.interleave_iff`: two such programs with the same request and
    product-calling bodies are valid-equal exactly when natively equal. Both
    replay to request-first form, and `ReplyQuery.request_lists_iff` applies
    with one choice model for the whole run. A late key duplicating the early
    one is a duplicate in the request-first list.
  - In `Interleave.Example`, `find(x); ask(); find(r)` sending the late
    payload is separated from sending the early payload (`late_ne_early`).
    With the late key `find(x)` the two sends are natively equal
    (`dup_equiv`).
  - Scope: exactly one early and one late query. Longer lists around the
    request, several requests, and keys mentioning earlier query answers are
    still missing.
  [Interleaved queries](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/Interleave/Thms.lean) ·
  [Lookups around a request](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/Interleave/Example/Thms.lean)
- Query blocks of any length around a shared request.
  - `Blocks.blocks_normal` covers an early block `q` over `Δ`, a request
    `g(a)` with `a` over `Δ`, and a late block `s` over `Δ.snoc R`. Either
    block may be empty. The program is natively equal to
    `r ← g(a); bindQueries K (body.rename (blockSlots K σq σs))` for any `K`
    containing the weakened early queries and the late queries.
  - The proof is uniform by substitution: `bind_beta` per block, the early
    substitution pushed through the request and the late block
    (`bind_bsubst`), and `bind_beta` for `K`.
  - `Blocks.blocks_iff`: two programs with the same request and their own
    blocks are valid-equal exactly when natively equal. The blocks may have
    different lengths, be empty, or repeat keys within or across the request.
    Both replay to one duplicate-free `K`, and `request_lists_iff` applies.
  - In `Blocks.Example`, `find(x); ask(); find(r)` is compared with
    `ask(); find(r); find(x)`:
    - the reply-keyed payload is natively equal across the schedules
      (`reply_equiv`), and so is the moved input-keyed payload
      (`input_equiv`);
    - the reply-keyed payload is separated from the input-keyed one
      (`reply_ne_input`).
  - Excluded: request arguments or keys that use an earlier pure answer, and
    several requests.
  [Query blocks](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/Blocks/Thms.lean) ·
  [Blocks of different lengths](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/Blocks/Example/Thms.lean)
- Query blocks along a shared spine of requests. A `Spine Φ Δ` is a finite
  sequence of requests whose arguments may use earlier replies. A
  `Sched Φ sp` places one fixed query block before each request and one after
  the last. Each block's keys are over the replies available at its position.
  - `Spine.spine_normal`: a schedule is natively its spine followed by any
    list `K` locating every block query, with the body read along
    `sch.slots`. The proof is one induction on the schedule that pushes a
    reply-preserving typed substitution through every block and request.
  - `Spine.spine_cancel`: the spine heads cancel one by one in a single
    admissible choice model.
  - `Spine.spine_iff`: two schedules over the same effectful spine, with
    product-calling bodies, are valid-equal exactly when natively equal.
  - In `Spine.Example`, the spine is `ask(); relay(r₀)`:
    - `find(x)` scheduled before `ask` or between the requests gives natively
      equal programs (`x_equiv`);
    - the payload of `find(r₁)`, keyed on the relayed reply, is separated
      from that of `find(x)` (`r_ne_x`).
  - Excluded:
    - request arguments or keys that use a pure answer;
    - different spines on the two sides;
    - requests or pure queries inside the body.
  [Request spines](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/Spine/Thms.lean) ·
  [Two requests](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/Spine/Example/Thms.lean)
- Spine alignment without a given shared spine. `SpineAlign.spine_align`
  covers two schedules over possibly different effectful spines with pure
  product-calling leaves. If they are valid-equal, their spines are equal.
  It assumes a separated input environment and that every reply type of the
  first spine is inhabited.
  - The proof fixes one admissible choice model and one separated input.
  - A return against a pending request is impossible: only the request has an
    error outcome with an empty log.
  - Equal pending requests have the same operator and argument value. Separated
    symbolic-key injectivity then gives the same symbolic argument.
  - Only then is the head cancelled, at a reply chosen so that the reply
    context stays separated.
  - Without inhabited replies the result fails: after an empty reply, later
    requests are unobservable.
  - `SpineAlign.spines_iff` combines alignment with `Spine.spine_iff`.
  - In `SpineAlign.Example`, `ask()` is separated from `ask(); relay(r₀)`
    (`length_ne`), and `ask(); relay(r₀)` from `ask(); relay(x)` (`arg_ne`).
  - Excluded:
    - bodies that make requests or bind queries;
    - request arguments or keys that use a pure answer;
    - spines whose replies are not all inhabited.
  [Spine alignment](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/SpineAlign/Thms.lean) ·
  [Different spines](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/SpineAlign/Example/Thms.lean)
- Spines with empty replies, without inhabitance hypotheses.
  - `DeadReply.dead_collapse`: in a context with no environment of the
    separating model, typed terms are natively equal. The mixed reflection
    applies with a vacuous premise.
  - `DeadReply.separated_or_dead`: a context either has a separated
    environment or none at all.
  - `DeadReply.agree_of_validAt` is the reachable-prefix theorem. Valid-equal
    schedules with pure leaves issue the same requests until both end or until
    a shared request with an empty reply type (`Spine.Agree`).
  - `DeadReply.spines_iff_dead`: completeness for such schedules over any
    effectful spines. A dead input collapses; otherwise agreeing heads match
    by request congruence, dead suffixes collapse, and a common end reflects.
    An empty reply is not a missing request: the shared request stays
    observable.
  - In `DeadReply.Example`, with `halt : atom → empty`:
    - `ask(); halt(r₀); relay(r₀)` and `ask(); halt(r₀)` are natively equal
      (`dead_equiv`);
    - changing the last observable request to `halt(x)` separates
      (`dead_arg_ne`);
    - an empty input slot collapses everything (`initial_dead`).
  - Excluded: bodies that make requests or bind queries, and request arguments
    or keys that use a pure answer.
  [Dead replies](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/DeadReply/Thms.lean) ·
  [Empty-reply example](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/DeadReply/Example/Thms.lean)
- Queries keyed on a sum payload. `AdaptiveSum.sumCase_lists_iff` covers
  `case f(arg) of inl a ⇒ bindQueries ql bl | inr b ⇒ bindQueries qr br`.
  Branch keys may use the payload. Branch queries must not use `f`, must have
  non-product results, and bodies must be product-calling. Such programs are
  valid-equal exactly when natively equal.
  - To test a branch at payload `v`, an admissible choice is overridden at the
    evaluated key of `f(arg)` to answer `v`.
  - The branches avoid `f`, so their runs are unchanged by an explicit choice
    agreement (`mrun_congr_avoid`). `lists_reflect_runs` then applies.
  - In `AdaptiveSum.Example`, `case find(x) of inl a ⇒ look(a)` sending
    `look`'s payload is separated from sending `find`'s (`looked_ne_found`).
  - Limits:
    - branch queries reusing `f` could alias the prefix key and are excluded;
    - only one adaptive layer is covered.
  [Payload-keyed queries](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/AdaptiveSum/Thms.lean) ·
  [Looking up a payload](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/AdaptiveSum/Example/Thms.lean)
- Payload-keyed queries reusing the prefix operator.
  - `AdaptiveAlias.sumCase_keys_iff`: branch queries may reuse `f` at any
    typed key other than the weakened prefix key `branchKey f arg`.
    - At a separated branch environment distinct typed keys have distinct
      codes. This includes `f(payload)` against `f(arg)`, which alias
      elsewhere.
    - So overriding one admissible choice at the evaluated prefix key leaves
      every branch answer unchanged (`pin_agree_key`).
  - `AdaptiveAlias.alias_collapse`: an exactly repeated prefix query at the
    head of its left branch is natively the known injection `inl a`, by
    `letBeta` and `case_known`.
  - In `AdaptiveAlias.Example`:
    - sending `find(a)`'s payload is separated from sending `a`
      (`second_ne_first`);
    - repeating `find(x)` and sending its payload is natively equal to
      sending `a` (`again_equiv`).
  - Scope:
    - repeats are collapsed only at the head of the left branch;
    - general mixed lists and further adaptive layers are not assembled.
  [Reusing the prefix operator](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/AdaptiveAlias/Thms.lean) ·
  [Looking up again](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/AdaptiveAlias/Example/Thms.lean)
- One adaptive layer with arbitrary mixed branch lists.
  `AdaptiveMixed.sumCase_mixed_iff` covers both branches of both programs.
  Their lists may contain payload-keyed queries, reuse `f`, and repeat the
  prefix key exactly at any positions. Each branch is normalized natively:
  - `bind_beta` turns the list into one substitution;
  - every exact repeat becomes the payload injection (`alias_collapse`,
    `AdaptiveMixed.alias_collapse_inr`, both by `case_known`);
  - the rest is read along the typed slot map `subSlots` into a filtered
    duplicate-free list.
  `sumCase_keys_iff` then applies.
  - In `AdaptiveMixed.Example`, a repeat of `find(x)` after `find(a)`:
    - returning both answers equals returning `(find(a), inl a)`
      (`repeat_equiv`);
    - a right-branch repeat equals `inr u` (`repeat_right_equiv`);
    - returning both answers is separated from returning `find(a)` twice
      (`both_ne_twice`).
  - Multiple adaptive layers still need a path-indexed compatible pin
    environment and nested-injection collapse.
  [Mixed branch lists](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/AdaptiveMixed/Thms.lean) ·
  [Repeated lookup](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/AdaptiveMixed/Example/Thms.lean)
- Shared trees of pure sum queries. `SumTree.tree_iff` covers a shared finite
  tree of cases on fixed declared-pure sum queries. Internal keys may use
  ancestor payloads and reuse operators. Each program has its own leaf query
  lists and product-calling bodies. Valid equality then equals native
  equality, provided node and leaf keys avoid their ancestors' weakened keys.
  - The proof is a finite-depth induction. Its premise is equal runs in every
    admissible choice compatible with the path.
  - At each separated leaf environment, the path pins (ancestor keys at
    restricted environments, extracted payloads) are folded into any
    admissible choice. Distinct codes keep earlier pins (`build`).
  - Key agreement returns to the original model (`leaf_agree`), and
    `lists_reflect_runs` reflects each leaf.
  - In `SumTree.Example`, `case find(x) of inl a ⇒ case find(a) of inl b ⇒ …`
    sending `b` is separated from sending `a` (`inner_ne_outer`).
  - Excluded:
    - trees that differ between the programs;
    - exact ancestor repeats (leaf repeats are covered by `tree_repeats_iff`
      below);
    - effectful requests inside trees, including request arguments that depend
      on pure payloads.
  [Sum trees](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/SumTree/Thms.lean) ·
  [Nested lookups](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/SumTree/Example/Thms.lean)
- Leaf repeats in shared sum trees. `SumTree.tree_repeats_iff` extends
  `tree_iff`: leaf lists may exactly repeat any ancestor key, weakened to the
  leaf, at any positions, mixed with new payload-keyed keys (`LeafOK`). Node
  keys must still avoid their ancestors' keys (`KeysOK`).
  - `SumTree.tree_normalize` is the native step. A typed known-key list maps
    each weakened ancestor key to its payload injection. At each node the
    whole subtree is the instantiation of a hole form, whose hole slot is
    threaded through every descendant branch. `case_known` fills the hole
    with the injection under the node's own case (`collapse_hole_left`,
    `collapse_hole_right`).
  - Each leaf then drops its known entries by a typed filter/slot
    substitution. `tree_iff` applies to the normalized fills, and validity
    transfers by soundness.
  - In `TreeRepeat.Example`, `leaf₁` of the nested `find` tree runs
    `find(x); find(b); find(a)`. Sending the left payload of the `find(x)`
    answer is natively sending `a`, and the same for `find(a)` and `b`.
    The two programs remain separated.
  - Internal nodes that exactly repeat an ancestor key are handled by
    `tree_prune_iff` below.
  [Leaf repeats](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/TreeRepeat/Thms.lean) ·
  [Repeated nested lookups](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/TreeRepeat/Example/Thms.lean)
- Node repeats in shared sum trees. `SumTree.tree_prune_iff` drops the
  last key condition: node and leaf keys may exactly repeat ancestor keys.
  It needs only declared-pure node operators (`NodesPure`) and `LeafOK`
  leaves.
  - `SumTree.tree_prune` picks one pruned tree, before any fill, whose node
    keys avoid their ancestors' keys. Every fill is natively a fill of it.
  - Each round reads every node scrutinee that repeats an ancestor key as
    the payload injection. A hole form threads a slot through every
    descendant branch, and `case_known` fills it only under the ancestor's
    own case.
  - A node now casing on `inl a` or `inr a` is replaced by its known branch
    (case and let beta). That branch is renamed by the typed contraction
    sending its payload slot to `a` (`term_rename`).
  - Rounds repeat while the tree shrinks, since contraction can create new
    repeats. Then `tree_repeats_iff` applies.
  - In `TreePrune.Example`, `case find(x) of inl a ⇒ case find(x) of inl a'
    ⇒ case find(a') of …`:
    - the unreachable `inr` branch of the repeat is irrelevant
      (`dead_irrelevant`, `dead_valid`);
    - sending `a'` is natively sending `a` (`payload_reused`).
  [Node repeats](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/TreePrune/Thms.lean) ·
  [Internal repeat](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/TreePrune/Example/Thms.lean)
- Shared control trees of pure cases and requests. `ControlTree.tree_iff`
  joins the sum-tree and request fragments. A shared finite tree may
  interleave, in any order:
  - cases on fixed declared-pure sum queries;
  - effectful requests whose replies stay bound.

  Request arguments may use earlier payloads and replies, and later keys may
  use replies. Each program has its own leaf query lists and product-calling
  bodies.
  - Case keys still avoid their ancestors' keys, and leaf queries avoid the
    path's case keys.
  - The induction extends `SumTree`'s. A request adds a `TreePath.req` step,
    which installs no pin and only weakens keys. In the same compatible
    model, the shared pending request is cancelled at the child's own reply
    (`pending_cancel`), so no reply type has to be inhabited. Native request
    congruence rebuilds the node. Leaves reuse the pin fold and leaf
    agreement.
  - In `ControlTree.Example`, in `case find(x) of inl a ⇒ r ← relay(a); case
    find(r) of inl b ⇒ …`, sending `b` is separated from sending `r`
    (`payload_ne_reply`).
  - Open: requests inside leaf query lists. Exact repeats and different
    test trees are handled below.
  [Control trees](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/ControlTree/Thms.lean) ·
  [Request between lookups](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/ControlTree/Example/Thms.lean)
- Exact repeats in control trees. `ControlTree.tree_repeats_iff` and
  `ControlTree.tree_prune_iff` port the pure-tree normalizations across
  requests. Case keys and leaf queries may repeat ancestor case keys across
  any number of requests, given `OpsOK` (pure cases, effectful requests) and
  `LeafOK`.
  - Known keys and case holes are weakened through each reply binder.
    Requests are never pinned, erased, commuted or duplicated.
  - Contracting a repeated case renames every request argument below it by
    the same typed contraction. `ControlTree.tree_prune` picks one pruned
    tree before any fill.
  - In `ControlNormal.Example`, `case find(x) of inl a ⇒ r ← relay(a); case
    find(x) of inl a' ⇒ case find(r) of …`:
    - the dead repeat branch is irrelevant;
    - sending `a'` is natively sending `a`;
    - sending `b` stays separated from sending `r`.
  - The pure-tree theorems are kept as they are. Deriving them from these
    would need a back-embedding of request-free control trees.
  [Control-tree repeats](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/ControlNormal/Thms.lean) ·
  [Repeat after a request](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/ControlNormal/Example/Thms.lean)
- Two different trees of fixed pure tests. `TestTree.tests_iff` compares
  programs whose test trees differ in:
  - order;
  - the subset of tests along each path;
  - stopping points.

  Tests are fixed declared-pure sum queries over the segment input. Leaves
  are product-calling bodies that may use their payloads and make requests.
  - `TestTree.shared_basis` replays both trees natively into one basis, the
    union of their keys. Each test becomes a case on its key's answer
    variable. Substituting the answers gives back the program exactly, so
    `bind_beta` applies. Leaves are only renamed, so effects stay in place.
    `lists_iff` then compares the hoisted programs.
  - `TestTree.case_insert` is native case insertion for a pure test whose
    branches ignore the payload.
  - In `TestTree.Example`, `find(x)` and `look(x)` are tested in opposite
    orders, each order omitting a test on one path. Sending the `find`
    payload is separated from sending the `look` payload.
  - Open:
    - keys on earlier payloads;
    - requests between tests;
    - a native commutation lemma for independent pure tests, which would
      give positive opposite-order equalities directly;
    - different request spines below a shared pure branching (via
      `spines_iff`).
  [Different test trees](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/TestTree/Thms.lean) ·
  [Opposite orders](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/TestTree/Example/Thms.lean)
- Different terminal spines below a shared control tree.
  `ControlTree.spine_iff` compares two programs that share a path-distinct
  control tree. At each leaf, each program has its own terminal spine of
  requests (operators, counts and arguments differ freely, using payloads
  and replies) and a pure product-calling body. No reply type has to be
  inhabited.
  - The induction premise is equal runs in admissible models compatible with
    the path, at separated environments, not unconditional validity.
  - At a leaf with a separated environment, the path pins are folded into a
    model. In that model, `align_agree` compares the pending or returned
    heads and arguments, so the spines agree up to their end or an empty
    reply. A leaf with no environment collapses natively.
  - Reflection follows the agreement:
    - each shared request extends the path by an unpinned `req` step;
    - empty replies collapse the two suffixes natively;
    - matching ends transfer runs by leaf agreement away from the pins.
  - In `ControlSpine.Example`, after `case find(x) of inl a`:
    - spines that differ after an empty-reply `ping(a)` coincide;
    - changing `send(x)` to `send(a)` separates.
  - Open:
    - query blocks scheduled inside terminal spines;
    - bodies that make requests;
    - different prefix trees.
  [Terminal spines](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/ControlSpine/Thms.lean) ·
  [Spines after a lookup](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/ControlSpine/Example/Thms.lean)
- Scheduled terminal spines below a shared control tree.
  `ControlTree.sched_iff` lets each terminal spine carry its own schedule of
  pure query blocks. Block keys may use matched payloads and available
  replies, never earlier block answers.
  - Each schedule is replayed natively to request-first form
    (`spine_normal`), and the path premise moves with it.
  - Path-compatible alignment and request cancellation then reach the common
    live end. Pin agreement plus `lists_reflect_runs` reflects the two
    different lists. An empty reply collapses the suffixes natively, with no
    condition on unreachable parts.
  - Leaf block queries must avoid the weakened path keys
    (`SchedLeaf.Avoids`), so one admissible model serves both the prefix and
    the terminal queries.
  - In `ControlSched.Example`, after `case find(x) of inl a`:
    - moving `look(a)` across `r ← relay(a)` (before the reply-keyed
      `find(r)`) gives native equality;
    - sending `r` vs `a` after the same lookups separates.
  - Next for different pure-test orders inside effectful segments:
    - hoist each segment's tests (`TestTree.shared_basis`) into a `Sched`
      block right after the segment's request, over the replies available
      there;
    - prove a typed replay for bodies that are case trees on answer
      variables segmented by requests;
    - then apply `sched_iff`.

    The missing piece is that native replay, not a new reflection.
  - Open:
    - block queries repeating a prefix key (documented avoidance);
    - bodies that make requests;
    - different prefix trees.
  [Scheduled spines](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/ControlSched/Thms.lean) ·
  [Scheduled spines after a lookup](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/ControlSched/Example/Thms.lean)
- Different test trees as terminal segments. `ControlTree.test_iff` places
  different-order test trees below an arbitrary shared, path-distinct mixed
  control tree. Each program's tests are over the leaf's entry context, so
  they may use earlier payloads and replies; they may be reordered, omitted
  and stopped differently. Bodies are product-calling and may make requests.
  - The two trees are replayed into one union basis at the leaf
    (`TestTree.shared_basis`), segment-locally, so prefix requests are never
    moved.
  - The path premise moves to the replayed programs. Pin agreement, with the
    keys avoiding the weakened prefix case keys, makes it hold in every
    admissible model, and `lists_reflect_runs` reflects.
  - In `ControlTest.Example`, after `case find(x) of inl a ⇒ r ← relay(a)`:
    - opposite orders of `find(r)` and `look(a)` with the same observable
      result are natively equal;
    - sending the `find(r)` payload versus the `look(a)` payload separates.
  - Open:
    - tests straddling different or branch-dependent requests;
    - exact repeats of prefix keys among the tests;
    - different prefix trees.
  [Terminal test trees](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/ControlTest/Thms.lean) ·
  [Opposite orders after a request](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/ControlTest/Example/Thms.lean)
- Reordering pure tests with arbitrary continuations. `case_commute` is the
  native commutation of two independent declared-pure sum tests. The
  residual continuations are arbitrary well-typed terms, with any requests,
  and only their two payload slots are swapped.
  - The proof uses a hole form for the inner scrutinee. `letBeta`,
    `caseEta` and `bindLetCase` split on the known payload, then case and
    let beta select the residual. No residual agreement is assumed.
  - `twoTests_commute` moves spine leaves across the two orders
    (`swapFill`, `SpineLeaf.rename`). `commute_iff` gives completeness for
    two keys in either order, each program with its own payload-dependent
    terminal request spines, through `ControlTree.spine_iff`.
  - In `TestCommute.Example`, `find(x)` and `look(x)` are tested in either
    order before `send`:
    - the same payload-dependent program in both orders is natively equal;
    - changing the reachable argument from `a` to `b` separates.
  - Next: tests between different requests are not hoisted. The explicit
    full case basis is below (`basis_replay`).
  [Commuting tests](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/TestCommute/Thms.lean) ·
  [Either order before a request](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/TestCommute/Example/Thms.lean)
- An explicit basis for different test trees. `basis_replay` replays a test
  tree with arbitrary well-typed residuals into the full case basis
  `basisTree B` of a duplicate-free key list `B` covering it. This tree tests
  every key in order on every path and depends on `B` only.
  - The basis cases are inserted around the whole program by repeated
    `case_insert`.
  - One control-tree pruning round then specializes each copy. Every
    original test repeats a basis ancestor, and is read via `case_known`
    under that ancestor's case. Case beta and a typed contraction select the
    residual. The pruned tree is exactly `basisTree B`.
  - Spine residuals stay spine leaves (`basis_replay_spine`).
    `basis_keysOK` proves the basis path-distinct.
  - `basis_iff` gives completeness for two test trees with different
    orders, omitted tests and stopping points, each with its own
    payload-dependent terminal spines.
  - In `TestBasis.Example`, three keys are tested in different orders, and
    one tree omits tests:
    - sending different selected payloads separates;
    - an omitted test is natively equal.
  - Open:
    - keys on earlier payloads;
    - tests between different requests.
  [Explicit basis](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/TestBasis/Thms.lean) ·
  [Three lookups](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/TestBasis/Example/Thms.lean)
- Different test segments around a request. `twoseg_iff` compares two
  independently given programs. Each is a first segment of fixed pure tests,
  then at every leaf its own request (with an argument on selected
  payloads), then a second segment of fixed pure tests over the reply,
  ending in terminal request spines.
  - The first segments are replayed into one common basis, with request
    residuals carried through every renaming.
  - At each basis leaf, under the path premise, the pending request heads are
    compared and the symbolic argument recovered. The request is cancelled at
    the child's reply, under an unpinned path step.
  - The second segments are compared on the child context
    (`basis_path_reflect`, a path-compatible common-basis reflection). No
    query is hoisted through the request.
  - Second-segment keys must mention the reply, so they avoid every pin. No
    nonaliasing or reply inhabitance is assumed.
  - In `TwoSeg.Example`:
    - different test orders before and after a reachable `relay(a)`, with
      the reply-keyed `find(r)` afterwards, are natively equal;
    - relaying `a` versus `x` separates.
  - Open:
    - tests across branch-dependent requests.
    Finite depth beyond two is below.
  [Two segments](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/TwoSeg/Thms.lean) ·
  [Tests around a request](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/TwoSeg/Example/Thms.lean)
- Test segments around requests, to any finite depth. `deep_iff` compares
  two independently given programs of the same depth `k`: test trees whose
  leaves (kit `segKit pe k`) are, at depth `k + 1`, a request followed by
  its own next segment of fixed pure tests over the reply, and at depth `0`,
  terminal request spines.
  - The proof is by induction on `k`, over a residual kit that is lawful
    (renaming commutes with terms and `ok`) and reflects below any path.
  - Common-basis replay carries a segment's residuals through insertion,
    contraction and pruning as residuals of the same kit.
  - At each reachable basis leaf, request heads are compared and cancelled
    in one compatible admissible choice, then the next segment is compared
    at the child context. Empty leaves collapse natively.
  - Keys after a request must mention its reply (`UsesTop`), preserved by
    renaming.
  - Restrictions: equal depth (a synchronized cut: every path issues
    exactly `k` segment requests, so requests are only compared with
    requests and terminal spines may issue requests), and fixed tests per
    segment (no adaptive payload-keyed tests within a segment). Equal depth
    is lifted below.
  - In `DeepSeg.Example`, three segments around two reachable requests
    `relay(a)` and `relay(b)`:
    - different test orders in segments 1 and 2 are natively equal;
    - relaying `b` versus `r₁` at the second request separates.
  [Any depth](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/DeepSeg/Thms.lean) ·
  [Three segments](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/DeepSeg/Example/Thms.lean)
- Segments that may return or request, at different depths. `ragged_iff`
  compares two independently given programs with their own bounds. After
  each fixed-test segment, each branch either returns (a pure
  product-calling body, whose run returns without any request) or issues
  one request and runs its next segment (`raggedKit pe k`).
  - There is no synchronized cut. Terminal request spines are unrolled into
    request steps with empty segments (`unroll`), so no effectful terminal
    grammar remains.
  - The proof is by induction on the bound, reusing the lawful residual
    replay at each segment. At a reachable basis leaf, in one compatible
    admissible choice, a return is a value and a request is pending
    (`cross_ret_req`). Matching requests are cancelled across the reply.
    Lifting to a larger bound keeps bodies and derivations.
  - A context without environment collapses natively. An empty reply
    collapses only the continuation; the request stays observable.
  - Remaining restrictions: fixed tests per segment (no adaptive
    payload-keyed tests within a segment), and phase freshness (keys after a
    request mention its reply, `UsesTop`; relaxed below).
  - In `Ragged.Example`, with tests in different orders:
    - after a shared `halt(a)` with an empty reply, a bound-2 program
      issuing `relay(x)` and a bound-1 program returning are natively equal;
    - returning where the other requests `halt(a)` separates.
  [Ragged depth](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/Ragged/Thms.lean) ·
  [Depths after an empty reply](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/Ragged/Example/Thms.lean)
- Ranked test phases: later keys over earlier slots. `phase_iff` extends
  `ragged_iff`: a segment after a request may test keys over earlier slots
  only, without mentioning the latest reply, under a rank `rk` on
  operations shared by both programs. Keys at depth `d` have
  `RankOK rk d`: rank at most `d`, and rank exactly `d` or mentioning the
  latest reply.
  - The reflection checks a path invariant: every pin on the reflected path
    has rank at most the depth. Common-basis extension keeps it, including
    tests that only one program has. So each continuation avoids every
    resulting basis pin.
  - `RankOK` survives renaming and contraction (`rankOK_up`). With `rk = 0`
    it is `UsesTop` (`rankOK_zero`).
  - Not covered: adaptive within-segment keys; later keys equal to earlier
    pins of the same rank (no whole-program repeat pruning through
    requests); avoidance beyond the rank discipline.
  - In `Phase.Example`, after `relay(a)` the next segment tests `look(x)`,
    which does not mention the reply. It passes the rank condition but not
    `UsesTop`:
    - adding `peek(x)` before the request is natively equal;
    - sending the later payload `b` versus `a` separates.
  [Ranked phases](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/Phase/Thms.lean) ·
  [A later test over an earlier slot](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/Phase/Example/Thms.lean)
- Recalling a pure key after a request: a native replay step across one
  typed intervening request. Under `case e of inl x ⇒ …`, a later test of
  the same pure key, weakened across the reply binder of `r ← g(a)`, is
  natively its `inl` branch, renamed by a typed contraction onto `x`. The
  request and the outer `inr` branch stay in place. The `inr` side is
  symmetric (`recall_left`, `recall_right`).
  - For request steps of any lawful kit (`step_recall_left`/`right`), the
    next segment becomes its kept subtree. Residuals, including their
    request arguments, are renamed through the contraction and stay `ok`
    (`step_recall_ok_left`/`right`).
  - The equality holds for the enclosing case that binds the key, not for
    the open leaf.
  - In `Recall.Example`:
    - re-testing `find(x)` after `relay(a)` is natively sending `a`;
    - a `peek(x)` tested only after the request is natively the program
      testing it before, as a common basis would insert;
    - both programs get completeness against any `raggedKit` program,
      through these native equalities;
    - sending the recalled payload versus `a` separates.
  - Open:
    - rank-free comparison of two arbitrary segment trees with repeats,
      which needs this step along every common-basis path, at any position
      and request depth (one request level is done below);
    - adaptive keys.
  [Recall](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/Recall/Thms.lean) ·
  [Recalling after a request](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/Recall/Example/Thms.lean)
- Rank-free completeness across one request. `seg2_iff_spine` and
  `seg2_iff_ret` compare two programs whose first segments' leaves return,
  or issue one request followed by a later segment of any pure tests,
  ending in spines or returns (`oneKit`). Later keys may repeat earlier
  keys, including keys only the other program tested, at any position.
  - Both first segments are replayed into their union basis.
  - The basis, request leaves and later segments are flattened into one
    control tree and pruned once natively (`round_equiv`); requests stay
    in place. `spec` reads the result back per later segment. Repeats of
    pins, including repeats below fresh later cases, are specialized at
    their tags by typed contraction, with residuals renamed lawfully.
  - Every surviving later key avoids every pin of its path (`spec_avoid`),
    so the second common-basis reflection applies at each reachable basis
    leaf.
  - In `SegSpec.Example`, a repeat of `find(x)` below the fresh case
    `peek(r)`, and a repeat of a basis-added `look(x)`, get completeness;
    their payloads are observed by a later `send`.
  - Open: more than one request boundary (the pass is applied at one
    level); adaptive keys.
  [One request](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/SegSpec/Thms.lean) ·
  [Repeated keys after a request](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/SegSpec/Example/Thms.lean)
- Recall at any depth below a case. `DeepRecallProofs.tree_recall_left`
  and `tree_recall_right`: under a case on a pure key, the whole
  continuation control tree, through any number of intervening cases and
  request binders, is natively its pruning with the key known, by
  `nodeP_left`, `termP_termQ` and `termQ_rnd`. Requests stay in place.
  `seg_recall_left` and `seg_recall_right` read a request followed by a
  later test tree back through `spec`, so a repeat anywhere in that tree is
  specialized.
  - In `DeepRecall.Example`, with three segments around two requests, a
    `look(x)` tested only in the third segment repeats a key that the
    second-segment common basis pins only after the first request. The
    program is natively equal to the program testing it in the second
    segment, gets completeness against ranked-phase programs, and its
    later payload is observed.
  - Rank-free completeness at any depth is below (`ctl_iff`). Adaptive
    keys remain separate.
  [Deeper repeat](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/DeepRecall/Example/Thms.lean)
- Rank-free completeness at any depth. `ctl_iff` compares two
  independently given control trees: fixed pure case tests and effectful
  requests in any finite interleaving, ending in returns. The trees may
  differ arbitrarily, including repeated keys, keys over earlier slots and
  stopping depths. No freshness, rank or avoidance condition is assumed.
  - The induction (`ClosureProofs.main`) runs under a typed path closure:
    the enclosing cases with their other branches, the reply binders, and
    the pins with their known values. Equal runs at every admissible
    choice compatible with the path give native equality of the two
    closed programs.
  - Under the closure, a subtree is natively its pruning at the closure's
    known keys (`PCtx.read`, `PCtx.prune`), and native closure equality
    transfers runs to the hole (`PCtx.desc`).
  - When neither tree prunes, one tree's case key is inserted around the
    other (`node_case`), and the children are compared under the extended
    closure. The new pin is known there even if only one side tested it.
  - Matching requests are compared and cancelled. A return against a
    request differs. Empty contexts collapse, keeping the request above.
  - In `Closure.Example`, a `look(x)` tested only after a second request,
    against a program testing it before, gets completeness directly;
    the two programs are natively equal, and changing the later payload
    separates.
  - Case keys are symbols over the current context, so payload-dependent
    keys within a segment, and keys over atom components of an earlier pair
    reply or the atom payload of an earlier sum reply, are covered. Keys
    that are not symbols remain open.
  [Any depth](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/Closure/Thms.lean) ·
  [Two requests](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/Closure/Example/Thms.lean)
- Compiling loop-free LetCase syntax. `Frag` is a syntax-directed fragment
  of typed LetCase terms: returns (pure, product-calling terms, including
  pure query blocks), `case f(s)` on a pure sum-valued call with a symbolic
  argument, `let r = g(s)` for an effectful request, and pure `let`s read by
  beta. `compile` turns every typed fragment term into a typed control tree
  with pure cases, effectful requests and returns, up to native equality.
  `frag_iff` then gives `AbortEquiv ↔ ValidAt` on the syntax itself.
  - `frag_tree`, `fragKit_*`, `tree_iff`: the test-tree programs of
    `Ragged`, `Phase`, `DeepSeg` and `SegSpec` are in the fragment, so any
    two of them compare, across kits and depths.
  - "Adaptive" keys: a key `look(a)` over the payload `a` of an earlier
    case in the same segment is a symbolic key, and is covered
    (`Frag.Example`).
  - Sequencing: `let x = m in k` with a bound computation `m` (`Comp`:
    cases, requests, pure and nested lets, symbolic returns) and any
    fragment continuation. `bind_tree` pushes the compiled continuation
    through `m` by `bindLetCase` and `bindLet`, and substitutes the returned
    symbol at each return. A case on a built injection and a `let₂` of a
    pair literal reduce by beta. In `Frag.Bind`, a let-bound case whose
    branch issues `relay(a)` feeds `send`. It gets completeness directly,
    equals its normal form natively, and a wrong argument or order
    separates.
  - Where the restriction comes from: keys and request arguments are
    symbols, so `Comp` returns must be symbols to keep them symbolic after
    substitution.
  - Product replies: `ControlTree.pair g a htrg t` is a request whose reply
    is a pair, bound as its two components, `let (x, y) = g(a) in t`. In
    the source, `Frag.pairReq` (`let (x, y) = g(s) in k`), `Frag.reqSplit`
    (`r ← g(s); let (x, y) = r in k`, by `bindPair`) and `Comp.pairReq`
    (inside a bound computation, by `bindLetPair`) compile to it, so either
    atom component can key a later pure case or argue a later request.
    - In `ctl_iff`, two pair requests with the same head are cancelled at
      the reply made of the two component slots of every separated
      environment below (`pair_child`), and the closure re-prunes below
      them. A request binding a product reply whole, against the same
      request destructured, is rewritten natively by reply eta
      (`reply_eta`: `pairEta`, `bindLetPair`, `letBeta`) before comparison.
    - The older shared-tree reflections (`ctl_reflect`, `test_reflect`,
      `spine_reflect`, `sched_reflect`, `req_reflect`, the kit
      reflections) and the pruning machinery handle the new node by the
      same cancellation and `let₂` congruence.
    - In `Frag.Pair`, `fetch(x)` replies `(a, b)`; `a` keys `look(a)`, and
      `b` or `a` is sent on the two branches. Three spellings are in the
      fragment and natively equal; sending `a` instead of `b` separates at
      the reply `(input 5, input 7)` with `look(input 5) = inl`. A reply
      returned whole against the same reply destructured and rebuilt gets
      completeness through reply eta.
  - Sum replies: `ControlTree.sum g a htrg l r` is a request whose reply is
    a sum, inspected once, `case g(a) of inl x ⇒ l | inr y ⇒ r`, with both
    branches kept. It is a deterministic observation of the fresh reply,
    not a pure query: no key is pinned, and the request stays before all
    reply-dependent work. In the source, `Frag.sumReq` (`case g(s) of …`),
    `Frag.reqCase` (`r ← g(s); case r of …`, by `bindCase`) and
    `Comp.sumReq` (by `bindLetCase`) compile to it.
    - In `ctl_iff`, two sum requests with the same head are compared in one
      admissible choice; each branch is compared under its own closure step
      (which keeps the other branch), with the pending request cancelled at
      that branch's tagged reply `inl x` or `inr y` (`sum_left`,
      `sum_right`). A reply bound whole against the same reply inspected is
      rewritten by `sum_reply_eta` (`caseEta`, `bindLetCase`, `letBeta`),
      the continuation read with the reply as `inl x` and `inr y`. An empty
      summand makes only its branch context dead, so only that continuation
      collapses; the request is still observed.
    - The older shared-tree reflections and the pruning machinery handle
      the sum node by the same per-branch cancellation and case congruence.
    - In `Frag.Sum`, `poll(x)` replies `inl a` or `inr b`; `a` keys
      `look(a)` and is sent, `b` is sent. The `case` and `r ← …; case r`
      spellings, and a bound-computation spelling, are natively equal.
      Sending `x` instead of the payload separates on each tag, at the
      replies `inl (input 5)` and `inr (input 7)`. With
      `stop : atom → atom + empty`, programs differing only on the empty
      branch are equal, while dropping `stop(x)` separates.
  - Replies of any finite shape (`ShapeReply`): `shape_iff` compares two
    programs `r ← g(a); t` and `r ← g'(a'); u` whose continuations are in
    the fragment at every outer shape of the reply type (`ShapeFrag`, a
    syntactic condition; finitely many shapes, none for an empty reply).
    The continuation may inspect the reply at any depth, key tests with its
    nested atoms, and use or rebuild the whole reply. The heads are aligned
    by their pending request; `shape_cancel` cancels it at each shape's
    value at every separated environment of the shape's context, pinning no
    pure operator; each shape is compared by `ClosureProofs.main`; the
    continuations are reassembled by `shape_ext_at`. In
    `ShapeReply.Example`, a `(atom × atom) + atom` reply is inspected two
    levels deep, its nested atom keys `look`, and the whole reply is passed
    to `keep`; this equals passing the rebuilt reply, and keeping
    `inl (a, a)` instead separates at `inl (input 5, input 7)`. With an
    empty reply, continuations collapse but the request is observed.
  - Typed shape dispatch (`ShapeClosure`): `Shape.disp R Γ k` rebuilds a
    term over a slot of type `R` from per-shape continuations, by native
    inspections only. `disp_eta` proves every typed term is natively the
    dispatch of its own shape openings, so shape extensionality is
    constructive (`disp_ext`). Reification (`disp_reify`:
    `s.open (disp k) ≡ k s`, natively, for any typed family, including the
    rebinding layout of pair shapes) and substitution naturality
    (`ShapeDispProofs.disp_bsubst`: substitution into the old context
    commutes with dispatch, extended under the reply slot and each shape's
    fresh atoms) are proved.
  - Shape requests under a shared mixed prefix (`MixedPrefix`):
    `prefix_shape_iff` compares two programs sharing a prefix of pinned pure
    case tests and requests (whole, pair and sum replies), each continuing
    with a request and a dispatch to control trees at every reply shape. The
    requests' operator and argument are recovered from validity. The proof
    adds a closure step `PCtx.shapeS` recording one chosen shape and keeping
    every other branch; it is a fill congruence (dispatch congruence),
    descends by cancelling the request at the shape's value and reifying the
    dispatch (`disp_reify`), and reads the prefix's pins into the chosen
    branch through the request and the dispatch (`disp_bsubst`, one pin at a
    time). The dispatches are exchanged one shape at a time
    (`ClosureProofs.shape_step`), each shape compared by
    `ClosureProofs.main`; a reply type without shapes leaves the request
    observable. In `MixedPrefix.Example`, after the pin `look(x) = inl y`
    and the request `z ← ping(y)`, `fetch(z)` replies `(atom × atom) + atom`;
    re-testing `look(x)` in the `inl (a, b)` branch is natively pruned
    under the prefix (not in the open branch), and keeping `a` instead of
    `b` separates by descent to the branch.
  - Shape trees (`ShapeTree`): a uniform tree of returns, pure tests on
    symbolic keys, and one effectful request node `r ← g(a); disp r` whose
    reply, of any finite type, is dispatched by outer shape, with a subtree
    per shape (whole, pair, sum and nested replies alike; none for an empty
    reply). `tree_iff` is rank-free completeness for two independently given
    shape trees with requests at any depth, any test order and depth, and
    different request heads: the heads are aligned from the runs. The proof
    (`ShapeTreeProofs.main`) runs top-down under the path closure, by
    induction on the number of tests and requests (a request counts one more
    than the sum over its shapes): a test on a pinned key is replaced by its
    known branch (`prune_node`, via `known_subst`), a fresh test is inserted
    around the other program, a return against a request is observed, and
    two aligned requests are compared shape by shape under `PCtx.shapeS`
    (`shape_step_t`). `src_iff` lifts this to source terms with a `ShapeSrc`
    witness (requests whose continuation is a witness at every shape
    opening, plus the beta steps for built injections and pairs), compiled by
    `disp_eta`. In `ShapeTree.Example`, `fetch(x)` replies
    `(atom × atom) + atom`; `look(a)` on a nested component is pinned, a
    second request `fetch(b)` follows, and re-testing `look(a)` in its branch
    is natively pruned; keeping `b'` instead of `a'` separates, and
    `halt(x)` with an empty reply is observed.
  - Sequencing with shape requests (`ShapeTree.Bind`): `ShapeSrc` is now
    typed (`ShapeSrc pe Γ C t`) and has `let x = m in k`, where `m` is a
    returning computation (`ShapeComp`: tests, requests with replies of any
    shape, nested sequencing and beta steps, ending in symbols such as pairs
    and injections built from nested payloads) and `k` is a witness at every
    shape of the bound value. `ShapeTreeProofs.graft` is a typed monadic
    bind: `let x = m in k` is natively a shape tree with `k` placed at the
    returning leaves of `m`, each returned symbol read through its shape
    (`symShape`, `symRen`), after `bindLetCase`/`bindLet` move the `let` past
    the tests and requests and `disp_eta` carries it into each reply shape.
    `src_iff` covers these terms with no supplied tree or equality. In
    `ShapeTree.Bind.Example`, `m` sends `fetch(y)` with a pinned payload,
    inspects the reply two levels deep and returns `inl b`; `k` sends the
    returned atom or keys `look` with it. The program is natively its
    inlined spelling, and keeping `a` instead of `b` separates.
  - Aborts with shape requests (`ShapeTree.Abort`): `ShapeSrc.abort` and
    `ShapeComp.abort` take a computation of type `empty` (now including a
    bare effectful request `g(a)`, `ShapeComp.op`); `abort m` is read as
    `let x = m in abort x` by the repaired empty-sequencing rule and grafted
    with the vacuous openings of `empty`, keeping `m`'s effects.
    `ShapeSrc.dead` and `ShapeComp.dead` admit any typed term over a context
    with an `empty` slot, compiled to `abort x` by `dead_collapse`. In the
    example, `abort halt(x)` is natively `let r = halt(x) in abort r` and
    `let r = halt(x) in keep(x)`, differs from `()`, and differs from
    `abort stop(x)`; a dead `inr e ⇒ abort e` branch after a request with
    reply `atom + empty` needs no witness.
  - Bound pure sum results (`ShapeTree.PureBind`): `ShapeSrc.pureBind` and
    `ShapeComp.pureBind` bind `b = f(s)` for a declared-pure `f` with result
    `A + B`, `A` and `B` atoms or unit (`Simple`), with the continuation a
    witness at every shape of the result. `pure_node` compiles it to the
    ordinary test node on the key `f(s)` (dispatch eta, `sum_eta`,
    `caseBeta`); later calls of `f(s)` are the same pinned key, so no new
    pure choice is made and no effect moves. In the example,
    `let b = isOn(x) in r ← ping(x); s ← send(b); case isOn(x) of …` is
    natively the same with `case b`, and sending `b` differs from sending
    `inl ()`.
  - Repeated pure calls (`ShapeSrc.pureReuse`, `ShapeComp.pureReuse`): in
    `let b = f(s) in K[f(s)]` with `f` declared pure, the repeated call is
    natively `b` (`pure_reuse`, by `letBeta` on both sides), anywhere in the
    continuation, e.g. as a request argument after effects. This does not
    cover compound pure payloads.
  - Symbolic pins (proof-level, `ShapeTreeProofs.SCtx`): a closure separate
    from the legacy `PCtx`, whose variable-injection pins (`ShapeK`) the
    control-tree pruning (`rnd`, `termQ_rnd`, `keysOK_of_size`) still relies
    on. An `SCtx` is a path of requests and pins
    `case f(a) of inl p ⇒ dispatch p at s ⇒ K[s] | inr _ ⇒ R`, where the
    payload `p : A` of a declared-pure `f` is opened at a shape `s` and every
    other shape and the other summand are carried. `known_subst` reads any
    later call `f(a)` whose key, transported through the later requests and
    shape extensions, is a known pin: it is replaced by the reconstructed
    whole tagged symbol `inl (s.symbol)` in the same branch, without a new
    query. `desc` descends from validity of the filled programs to equal
    runs at a separated environment and any admissible choice compatible
    with the path (`compat`). Pins exist on both tags (`pinL`, `pinR`).
    Realization (`ShapeTree.Pin.Leaf`): along a `Fresh` path, where each
    pin's typed key is not already known to its prefix, any admissible
    choice is patched at a separated environment into a compatible one
    (`build`, `realize`): distinct typed keys have distinct codes there, and
    each pin is a `pinChoice` update. A repeated key is read with its known
    value instead. Returns are reflected generically (`ret_reflect`) from
    any realizable compatibility predicate, since product-calling bodies do
    not consult the choice, giving the leaf cases `leaf_leaf` and `leaf_req`
    under symbolic pins.
  - Uniformly dispatched trees (`ShapeTree.Disp`): a `DispTree` test
    `case f(arg) of inl x ⇒ dispatch x | inr y ⇒ dispatch y` dispatches
    both payloads of a declared-pure call by shape, one child per shape of
    each summand, so payloads of any finite type (pairs, nested sums) are
    inspected; requests are shape-dispatched as in `ShapeTree`.
    `DispTree.disp_iff` is completeness for two independently given such
    trees, by strong induction on the number of tests and requests over all
    finite children, under `SCtx`. A test with an unknown typed key is
    inserted around the other program by pure-case eta (`eta_insert`) and
    compared shape by shape (`chain`) under fresh `pinL`/`pinR` steps, with
    run premises by one-step descent (`step_pinL`, `step_pinR`). A test with
    a known key is pruned: its known value is an injection of a shape symbol
    renamed into the current context (`kn_val`), and the test is natively
    that shape's child, renamed (`disp_at`, via `disp_reify_sub` at the
    renaming `relocR`). Requests are compared after their heads agree at a
    realized environment (`step_req`), and returns by `leaf_leaf`/`leaf_req`.
    A repeated key is never pinned again, so all pins stay fresh.
    `ShapeTree.Disp.Example` instantiates it for a pair payload re-tested
    after a request.
  - Source terms with compound pure payloads (`ShapeTree.Disp.Src`):
    `DispSrc`/`DispComp` are `ShapeSrc`/`ShapeComp` with `case f(s) of …`
    on summands of any finite type, given a witness at every shape opening
    of each payload, and `let q = f(s) in k` for any sum result, given a
    witness at every shape opening of `q`, so `k` may inspect `q` or use it
    whole (an opening reads it as the reconstructed tagged shape value).
    Only typing and opening witnesses are supplied. `DispSrc.dispSrc_iff`
    is completeness: each node compiles to one `DispTree` node (`test_of`
    by `disp_eta`/`disp_congr`; `pure_test` by `disp_eta`, `sum_eta` and
    reading the dispatch on the known injection; `graft` for sequencing),
    and the trees are compared by `disp_iff`. `ShapeTree.Disp.Src.Example`,
    over `look(x) : (atom × atom) + (atom + unit)`: sending the bound whole
    result after a request is natively its per-tag reconstruction;
    re-testing the call after the request is natively testing the bound
    result; two independently given programs are complete; keeping the
    other pair component separates semantically and natively.
  - Pure atom and product outputs as request arguments
    (`ShapeTree.FreeReq`, `ShapeTree.Disp.FreeArg`): request arguments of
    `SCtx`, `DispTree` and `DispSrc` are no longer only symbols but
    canonical symbolic values (`Free`): constructors over variables and
    atom projections of declared-pure calls whose result is generated from
    atoms, unit and products (`Free.app`), e.g. `send(hash(x))`,
    `send(hash(hash(x)))` or `send(let (a, b) = pairOf(x) in a)`. Such
    calls are neither requests nor choices: in every choice model they
    return their application codes (`mrun_free`). A pure bind
    `y ← hash(x); k` is a `beta` step. Two requests are compared at an
    input environment, whose atom slots hold distinct `Code.input`
    generators (`input_env`), where symbolic values are injective
    (`free_eval_injective`); slot separation alone does not suffice, since a
    slot may hold an application code (`collide_not_injective`).
  - Pure dispatch keys on pure outputs (`ShapeTree.Disp.FreeKey`): test keys
    of `SCtx`, `DispTree` and `DispSrc` (`case f(a) …`, `let q = f(a) in …`)
    are calls on canonical symbolic values too, e.g. `case test(hash(x))`.
    Known keys are typed `Free` queries, read exactly and renamed through
    pin and reply shapes. Realizing the pins (`SCtx.build`, `realize`) needs
    distinct keys to have distinct codes, which holds at separated input
    environments but not at every separated one; so the internal reflection
    goal (`SGoal`) and one-step descents assume `Separated ∧ InputEnv`
    (preserved by shape weakenings, `inputEnv_pull`), returns are reflected
    from input environments (`branch_reflect_inputs`, via
    `MixedProofs.abortEquiv_of_crun_inputs`), and descent through the
    closure (`SCtx.desc`) stays general. `disp_iff`, `dispSrc_iff` and
    `ValidAt` are unchanged. The example shows source completeness for
    `case test(hash(x))` against `let q = test(hash(x)) in case q …`, known-key
    pruning after an intervening request, and two distinct keys that are
    realized at input environments but collide at a separated one.
  - Destructuring a product-valued pure call (`ShapeTree.Disp.PureLet2`):
    `DispSrc.pureLet₂` covers `let (a, b) = f(v) in k` with `f` declared
    pure and `ProdTy`; the caller gives the typing of `k` and a witness for
    `k` at the call's projections (`Free.call`, `Free.unpair`).
    Compilation is `let₂_call`: the call is its canonical value
    (`SplitProofs.call_equiv`), then `pairBeta` and `letBeta`; no new law.
    The example uses the projections in a pure test key and a later request
    argument, proves native equality with the explicit projections,
    separates swapped projections, and applies completeness.
  - Sum-valued pure calls nested in arguments and keys
    (`ShapeTree.Disp.SumArg`): `DispSrc.unbeta` lifts any pure subterm to a
    `let` (`letBeta`), so `send(s(x))` and `case test2(s(x)) of …` become
    `pureBind` witnesses inspected at every shape of the result. Such calls
    are neither symbolic values nor effects. The per-shape witnesses of the
    bound form are written by hand there.
  - Derivation-directed compilation (`ShapeTree.Disp.ANF`): `PExpr` (pure
    argument expressions: variables, unit, nested declared-pure calls) and
    `AProg` (returns, pure binds, product destructurings, requests with any
    reply type, pure tests with any payload types over such expressions)
    give one structural witness per node, none indexed by shapes.
    `ANFProofs.compile` compiles every `AProg` program under every symbolic
    assignment of its context (substitution under binders explicit) by
    recursion on the witness: `cps` binds each pure argument to its
    canonical value, product-generated calls by `call_equiv` and every
    other pure call (a sum, or a product containing sums such as
    `atom × (atom + unit)`) by a whole-shape dispatch `DispTree.ptest`
    (`ptest_value`), and requests and tests enumerate their reply and
    payload shapes. `AProg.aprog_iff` is completeness at atomic contexts,
    assuming only `PureSum` (pure targets are sum-generated, so `empty`
    stays excluded from them). In the comparator a fresh `ptest` key is
    pinned to the whole shape symbol (`SCtx.pin`, realized by one patched
    choice value, not per-component choices), and a repeated key is pruned
    by reading that symbol (`known_subst`, `pin_localS`). `PExpr` covers every typing
    rule of pure terms (pairs, injections, `let`, `let₂`, `case`, `abort`
    and calls); `cps` sequences subterms left to right
    (`hole_assoc`: `let (F[a]) in k ≡ let a in let F in k`, by `letBeta`
    and `bindLet`), and `PExpr.of_typed` builds the witness from an ordinary
    typing derivation, so `PExpr.pure_iff` compares any two typed pure terms.
    `EExpr` adds requests in sequenced positions (call arguments, `let`
    bound terms, `let₂`/`case` scrutinees, `case` branches); `ecps` rewrites
    each former by its own core law first (`bindOp`, `bindLet`, `bindPair`,
    `bindCase`), so requests run in evaluation order, then substitutes only
    canonical values; requests are dispatched by reply shape (`req_value`),
    and an empty reply type disables the continuation. `EExpr.of_typed` and
    `EExpr.eff_iff` give completeness from ordinary typings at every bound
    context, provided constructor and `abort` arguments are pure
    (`CtorPure`; lifted below). Compound input slots are opened at their shapes by induction
    on their number (`ANFProofs.eff_reflect_count`: exchange, then
    `shape_ext_at`; an `empty` slot has no shapes). `CtorPure` is stable
    under pure substitution (`CtorPure.bsubst`), and runs move to each opened
    term along the opening (`mrun_open_pull`); `ValidAt` itself is used only
    at the original context. `ANF.Effect` shows `k1(k2(x))` natively equal
    to `let y = k2(x) in k1(y)` and separated from `k2(k1(x))`. `ANF.Slots`
    compares the two orders under `let₂` of a product slot and two levels
    of `case` on a nested-sum slot (separated, natively, by substitution),
    and equates them at an `empty` slot. Constructor arguments need no
    premise either: `pair_seq` (`pairEta` read backwards, then `pairBeta`,
    which has no purity premise) and `inl_seq`/`inr_seq` (`caseEta` read
    backwards, then `caseBetaL`/`caseBetaR`) sequence them natively, and
    `abort_seq` is the repaired empty-sequencing rule. `ctorLift` applies
    them everywhere, so `EExpr.typed_iff` is completeness for any two typed
    terms at any bound context. `ANF.Pair` shows `(k1(x), k2(x))` natively
    sequenced left to right and separated from the swapped order.
    `ANF.Shaped` uses `p : atom → atom × (unit + atom)`: re-querying `p(x)`
    after a request is natively the first answer (`retest_equiv`, from the
    comparator with a run premise checked by evaluation), and forwarding
    the nested payload separates from forwarding the other component.
    Ordered outward acyclic ΛSSA (`Bridge.Acyclic.Native.Ordered`): in one
    ordered model, native endpoint order is order of the compiled LetCase
    arrows (`Endpoint.denote_le_iff_code`: the context comparison is an
    isomorphism, the singleton exit injection has a retraction, and region
    witnesses are coherent over free type codes). Over `TSig` at
    `TEff.pure` and `tTheory`, the test models are ordered models of the
    class (`PreTest.testModel_coherent`, `testModel_pure`,
    `testModel_sound`) whose LetCase arrows are the runs
    (`trun_le_of_testArrow`), so native `OrderedRegionValidity` of written
    endpoints is exactly `Refinement` of the compiled terms at any input
    context (`Endpoint.orderedRegionValidity_iff_refine`, `_iff_runs`,
    `_iff_leaves`, `_iff_compiledValid`). These relate the native semantic
    order to translated LetCase derivability; no native λSSA refinement
    derivation is claimed. `OrderedExample`: a written CFG with a nested
    request reply and generator tests is valid exactly for ordered labels,
    a strict label refinement holds one way only, and replacing the reply
    key `g(y)` by `g(a)` is rejected.
    Outward acyclic ΛSSA (`Bridge.Acyclic.Native.Typed`):
    `Endpoint.ValidAt pe` compares native region arrows in the model class
    of `Stop.Pure.ValidAt pe` restricted to coherent region witnesses (the
    restriction of the existing `Endpoint.Valid`, which is the case without
    declared-pure primitives, `validAt_iff_valid`). Soundness from repaired
    validity of the compiled LetCase holds at any purity test by model
    inclusion (`validAt_of_code`, via `denote_code` and `denote_caseIter`).
    At every purity test, every admissible choice model is a coherent
    Kleisli model (`kleisli_region_coherent_any`: the existing atom-carrier
    erasure argument, run with every primitive annotated effectful, since
    region coherence does not involve the annotation), so endpoint validity
    gives equal compiled runs (`choiceRuns_of_validAt`), and
    `EExpr.abortEquiv_of_choiceRuns` reflects them: under `PureInhabited pe`,
    endpoint validity at `pe` is exactly `AbortEquiv pe` of the compiled
    terms and exactly repaired validity of the compiled derivations
    (`validAt_iff_abortEquiv`, `validAt_iff_compiledValidAt`). Without
    declared-pure primitives this is the existing `Endpoint.Valid`
    (`valid_iff_abortEquiv`, `Code.endpoint_valid_iff`) at every input
    context; `PureFreeExample` uses an `empty` input, which is not structural,
    where `k(())` and `let y = k(()) in k(y)` (a one-block CFG) are valid.
    Ranked flat tables (`Bridge.Acyclic.Native.Typed.Flat`): a typed table
    whose entry reaches only ranked rows (`entryCheck`; unreachable rows,
    even cyclic ones, are not inspected) is written as the endpoint of its
    reachable expansion (`entryEndpoint`). The compiled LetCase runs as the
    original erased flat program at every raw primitive interpretation
    (`entryEndpoint_tree`), and in the categorical class endpoint validity
    is `AbortEquiv` of the compiled terms (`entryEndpoint_validAt_iff`); the
    two domains are separate statements (raw reflection, restricted to
    choice-induced primitives, is below), and no completeness for reachable
    cycles is claimed. `FlatExample` uses rows
    with a nonzero entry label and an unreachable self-loop. The typed
    observation criterion `entryEndpoint_validAt_iff_choiceRuns` states
    endpoint validity as equal runs of the compiled derivations in the
    admissible choice models (`ChoiceRuns`), and `entryEndpoint_valid_iff`
    specializes to the existing `Endpoint.Valid` without declared-pure
    primitives. Raw finite-history reflection (`PureAtom.RawChoice`): `choicePrimitive pe
    ch` is the raw primitive of a choice model (`prim_pure`,
    `prim_effectful`); `obs` reads typed finite histories of raw trees as
    `CObs` records them, pending calls included (`obs_request_bind`); by
    induction on LetCase derivations the erased term's histories are the
    choice-model run's outcomes (`run_obs`). For flat entries,
    `entryEndpoint_validAt_iff_obs` states endpoint validity as equality of
    the typed finite histories of the original erased flat programs (packed
    exits) under every choice-induced primitive at encoded separated
    environments, and equal packed raw trees there give validity
    (`entryEndpoint_validAt_of_tree_eq`). Its converse is false for this
    raw representation (`Flat.Boundary`): `br exit (k ())` and
    `let _ = k () in br exit ()` with `k : unit → unit` are valid, but their
    packed raw trees differ under every choice, since the raw continuation
    accepts the malformed reply `inl ()`. Open: unconstrained raw
    interpretations (not models of `ValidAt`) and reachable cycles.
    One reachable cycle, [`FlatLetCase.Cyclic.loopT`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Cyclic/Categorical/Thms.lean)
    (rejected by `entryCheck`): its erased run takes the back edge once and
    exits with `()` (`Cyclic.run`). In every strong Elgot Freyd model, two
    `contextualLoop_fixpoint` unfoldings take its singleton dispatcher to the
    arrow of the finite residual `br 0 ()` (`dispatcher_eq`, `loopT_denotes`).
    The chosen `denoteRegion` agrees when coproduct type formation is
    injective (`denoteRegion_loopT`; `Ty α` by `coprodInjective_ty`) or the
    model is `RegionTypingCoherent`. Without either, typing does not fix the
    row type (`Card` sums sizes), and uniqueness is not claimed. This
    certifies one bounded run only; it is not a cyclic completeness result.
    Cyclic positional tables compile to one LetIter loop
    ([`Table.iter_denote`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Iter/Thms.lean)):
    the state is the packed sum of the block parameter types, the body cases
    on it and routes local targets to `inr` and ordered exits to `inl`. For
    every table (back edges included, no ranking) the compiled loop's
    denotation is the entry value followed by the native dispatcher
    `resultAt` and exit packing, in strong Elgot Freyd models with a central
    unit and a shared tensor comparison at the loop state (both hold in the
    repaired class). The proof conjugates the native step by the packing
    isomorphism (pure uniformity), with no unfolding.
    For the original λSSA region the same holds at `denoteRegion`
    ([`Table.toSSA_denote_iter`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Iter/Region/Thms.lean)):
    with a LetCase entry operand, the region arrow is the compiled loop's
    LetIter arrow after `contextMap`, under `RegionTypingCoherent` in addition.
    Flat CFG block and entry code (`let`, `let₂`, `case`, jumps) compiles to
    LetIter code with the same structural region arrow
    ([`Body.iterD_denotes`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Thms.lean)):
    after `contextMap`, jumps are packed into `coprod (packed exits)
    (packed block parameters)` and `decodeAll` restores the original labels.
    A whole cyclic flat graph with captured variables is one LetIter loop
    ([`Witness.graphD_denotes`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Graph/Thms.lean)):
    `case (entry) (exit) (iter state (dispatch))`, whose arrow after
    `contextMap` and `unpackLabel` is a structural denotation of the original
    `.cfg` region (back edges allowed, at least one block), given a central
    unit and a central transported diagonal of the captured context. The
    proof relates the two loops by the pure state map `snd ≫ packLabel`
    (contextual uniformity) without unfolding either.
    Validity of compiled flat graphs is LetIter abort equivalence
    ([`Witness.graph_valid_iff_iterAbortEquiv`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Graph/Validity/Thms.lean)),
    reduces to LetCase `AbortEquiv` under finite certificates
    (`graph_valid_iff_abortEquiv`), and gives equal `denoteRegion` of the
    original regions in coherent repaired-class models. Flat code carries
    constant tags, so a certificate can cross a reachable cycle:
    [`loopT_cert`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Cyclic/Certified/Thms.lean)
    unfolds the compiled `loopT` twice to `inl ()`, and `loopT_regionDenotes`
    recovers, through the general bridge, the residual found directly by
    `Cyclic.loopT_denotes`. Loops without a finite certificate are not covered.
    Operationally
    ([`runTm_graphTm`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Run/Thms.lean)),
    the raw erased run of the compiled LetIter loop (`runTm`, with `iter` as
    the actual weak interaction-tree iterator) equals the run of the original
    flat graph under `Interaction.region`, with exits packed. This holds for
    every raw primitive and environment, any number of blocks, and no typing,
    ranking or certificate. The equality is weak bisimilarity, so typed
    finite histories of choice-induced primitives coincide
    (`obs_runTm_graphTm`). Regression: an effectful polling loop repeats
    without bound (`poll_pending`, `poll_done`), and an effect-free self loop
    is silent divergence with no observation (`spin_obs`). This preserves
    behavior between a graph and its compilation; it is not an adequacy
    criterion between different programs.
    Valid LetIter equations, loops included, hold in every admissible choice
    model: `irun` runs a LetIter derivation in the finite-history monad
    `CObs`, whose Elgot iteration is the least fixed point of finite runs, and
    [`irun_choice_eq_of_valid`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Thms.lean)
    applies repaired validity to the existing Kleisli model of `CObs`.
    The raw run computes those typed runs, loops included
    ([`irun_obs`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Run/Thms.lean)):
    under the primitive of a total choice, at the encoding of a typed
    environment, the typed finite histories of `runTm` are exactly the outcomes
    of `irun (choiceModel pe ch)`. There is no certificate or ranking: both
    iterations are unions of their finite unrollings (finite traces of weak
    iteration; least-fixed-point iterates of `CObs`), which agree level by
    level. Regression: the compiled `pollG` and `spinG` loops
    (`poll_irun_pending`, `poll_irun_done`, `spin_irun`).
    Hence cyclic observational soundness
    ([`obs_eq_of_abortEquiv`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Sound/Thms.lean)):
    repaired validity or LetIter `AbortEquiv` gives equal typed histories of
    the raw runs under every total choice, at every encoded environment. For
    typed flat graphs this holds of the original flat runs
    (`Witness.region_obs_eq_of_valid`), in particular when their `.cfg`
    regions are valid (`Witness.region_obs_eq_of_regionValidity`). Regression: programs abort-equivalent
    to the compiled `pollG` loop have its unbounded pending histories.
    Neither `pollG` nor `spinG` is abort-equivalent to an immediate return.
    The converse is pinned as `CyclicReflection pe`
    ([`Observe/Reflect`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Reflect/Thms.lean)):
    for fixed `pe` and signature, equal raw observations (`ObsRuns`, at
    separated encoded environments) imply LetIter `AbortEquiv`. `ObsRuns` is
    exactly equality of the typed runs `irun` (`obsRuns_iff_irun`). Without an
    inhabitation hypothesis the converse is false: with a pure
    `f : atom → empty`, no choice is total, and a Kleisli model with empty
    atoms separates `inl ()` from `inr ()` (`not_cyclicReflection`). Under
    `PureInhabited`, loops with finite-unfolding certificates reflect
    (`abortEquiv_iff_obsRuns_of_unfold`, through the acyclic separating
    theorem). Regression: the twice-iterating loop `loop k1 k2` has raw
    observations different from `k2(k1(x))` (`loop_not_obsRuns_nest21`).
    General loops are not covered. The choice models are Herbrand
    interpretations of the pure primitives, so by Luckham–Park–Paterson
    (divergence of flowchart schemes under all interpretations is not
    partially decidable) and the recursive enumerability of LetIter
    derivations, full reflection is expected to fail for signatures with
    product-valued pure primitives and a pure test. That argument is cited,
    not formalized. The case without pure sum-valued tests is open.
    Equal observations of one-request loops invert to a step relation
    ([`oneStep_inversion`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Invert/Thms.lean)).
    For a loop that makes exactly one visible request per step, equal
    outcomes from two states give the same first request. For every reply
    they also give the same exit, or continuation states with equal
    outcomes. The proof cancels the leading event, and the pending first
    request separates exits from continuations. Regression: the two parity
    states of a flipping polling loop differ (`flip_states_differ`).
    In a sharply scoped fragment the quotient is constructed rather than
    supplied
    ([`iter_abortEquiv_of_obsRuns_oneStep`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Quotient/Thms.lean)).
    The fragment: a fully visible signature, closed programs, enumeration
    states, and loop-free bodies making exactly one visible request per step.
    There, equal raw observations of two loops give LetIter `AbortEquiv`
    (`abortEquiv_iff_obsRuns_oneStep`). The construction:
    - the loops are combined into one loop on `S + S'`;
    - `repC` picks a canonical representative of each class of equal
      outcomes;
    - the state maps and the dispatcher are pure case trees (`realize`)
      built from `repC`;
    - by inversion, the uniformity squares hold observationally.
    Regression: a polling loop and a parity-tracking one, equated from
    semantic whole-run equality (`parity_poll_abortEquiv`). Out of scope:
    regrouped steps, pure tests, captured variables and non-enumeration
    states.
    Regrouped requests reduce to one request per step
    ([`regroup_abortEquiv`](../../../Silmaril/SSA/Isotope/LetIter/Regroup/Thms.lean)).
    A two-phase loop is natively equal to its phase-split loop on `S + M`,
    whose enumeration component records the next phase. The phases are
    one-variable terms `p₁ : S ⊢ B + M` and `p₂ : M ⊢ B + S`. The derivation
    is a dinaturality instance from the LetIter axioms (uniformity along
    `inl`, `fixpoint`, `codiagonal`, commuting conversions); no observation
    is used. Composed with the constructed quotient, a loop polling twice
    per iteration (`twoPoll`, exiting after any terminal reply) equals the
    one-poll loop (`two_one_poll_abortEquiv`). #7831 alone does not apply,
    because one step of `twoPoll` completes two exchanges
    (`twoBody_not_oneStep`). Scope: two phases that read only their input.
    Bounded chains of visible phases split the same way
    ([`Chain.regroup_equiv`](../../../Silmaril/SSA/Isotope/LetIter/Regroup/Chain/Thms.lean)).
    A `Chain` lists `k` one-variable phases `p₀ : S ⊢ B + M₁`, …,
    `p_{k-1} : M_{k-1} ⊢ B + S`. Its intermediate types `Mᵢ` are explicit,
    and every phase may exit to `B`. The batched loop runs all phases per
    iteration. It is natively equal to the phase-split loop on
    `((S + M₁) + …) + M_{k-1}`, which runs one phase per iteration
    (`regroup_three_equiv` spells out `k = 3`). The proof is induction on
    the chain depth. The first phase is split off by `regroup`. Each later
    phase is split off by a passive-summand variant, which regroups the
    active summand of `C + A` behind a dispatcher for `C`; case-of-case
    moves the remaining batch's injection into its last phase. No
    observation, rank or outer-loop induction is used. Limits: phases read
    only their input (captures must be threaded through the `Mᵢ`); dispatch
    is on the continuation tag a phase chooses, and no pure test is moved
    between phases; the phases form a chain, so silent cycles between
    phases are not represented (loops inside one phase are allowed); no
    finiteness of state is needed.
    Batched one-request phase chains reflect from whole-run observations
    ([`PChain.batched_abortEquiv_iff_obsRuns`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Chain/Thms.lean)).
    A `PChain` lists closed, loop-free LetCase phases with their exact
    derivations and explicit intermediate types; it embeds as a #7888
    chain. Its hypotheses are:
    - the phase witness: in every choice model, each phase's run from every
      input is one visible request followed by a pure exit-or-next result
      (`PhaseOneStep`);
    - the loop state and every intermediate type are enumeration types;
    - the signature is fully visible.

    Under these hypotheses, two batched loops are `AbortEquiv` exactly when
    their raw observations agree, even with different chain lengths, and no
    maps are supplied. The split body is explicit LetCase code. Its
    one-request run is derived from the phase witnesses through the tag
    re-injections and the pure dispatch on the state tag (`split_oneStep`),
    not assumed. Observations move across phase splitting by soundness, and
    #7831's constructed quotient equates the split loops. Excluded:
    declared-pure primitives, silent (request-free) phases or transitions,
    captures, non-enumeration states, and bodies that are not a chain of
    one-request phases. General finite-state cyclic CFGs are not claimed.
    Regression: polling up to three times per iteration equals polling once
    (`three_one_poll_abortEquiv`). Its whole-run equality is computed by
    Elgot uniformity on the split loop.
    Closed one-request-block flat graphs reflect natively
    ([`Witness.regionValidity_iff_obs_oneRequest`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/OneRequest/Thms.lean)).
    Two original typed flat graphs have repaired-valid `.cfg` regions
    (#7686) exactly when their original flat runs have equal typed weak
    observations under every total choice. They may differ in size, and no
    maps are supplied. The graphs must satisfy:
    - no captures;
    - the entry jumps to a block, with a fixed-value argument;
    - enumeration block parameters;
    - a fully visible signature;
    - each block's compiled code makes one visible request followed by a
      pure exit-or-jump (the #7913 phase witness, per block).

    The bridge to the compiled loop is checked structurally:
    - `dispatchG_graph_succ` proves, for every graph, the `hbody` premise of
      `graphTm_equiv_iter` that was previously computed per graph;
    - `graphTm_equiv_loop` exhibits the compiled loop as the embedding of
      explicit LetCase code (`graphBodyL`), with a derivation from the
      graph's typing witness;
    - the loop body's one-request run is assembled from the block witnesses
      through the pure dispatch on the packed state;
    - #7831 then equates the loops.

    The compiled graph loop is already in phase-split form. #7913 enters
    when a graph is compared with a batched phase-chain program
    (`graph_batched_abortEquiv_iff_obs`). Regression: a closed three-block
    polling chain with early exits against a one-block polling graph, with
    every hypothesis discharged on the actual graphs (`poll3_poll1_iff`).
    Excluded: captures, branching or exiting entries, non-enumeration
    parameters, silent or multi-request blocks, declared-pure primitives,
    and RTL.
    The per-block witness follows from the written syntax
    ([`Witness.regionValidity_iff_obs_syntactic`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/OneRequest/Syntactic/Thms.lean)).
    An operation-free LetCase term runs purely, to a single value in every
    model (`mrun_opFree'`). So a block `let₁ (op f x) k` with operation-free
    `x` and `k` (the boolean `oneRequestBlock`) is a one-request block in a
    fully visible signature (`Witness.block_phaseOneStep'`). Regression: the
    three-block polling chain, with every block discharged by `rfl`
    (`poll3_poll1_iff_syntactic`).
    Single flat blocks may also make several requests in a bounded straight
    line
    ([`chainGraph_regionValidity_iff_obs`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Inline/Thms.lean)).
    A `SegChain` is a typed chain of syntactic one-request segments. Label
    `0` continues to the next segment or, from the last, back to the loop
    head. Intermediate values pass through one typed variable. The block
    `SegChain.code` inlines the chain (`Flat.inline0`). For two or more
    segments it is not a one-request block.
    - *Normalization, derivable*:
      - `inline_equiv'`: inlining at label `0` is natively (LetIter `Equiv`)
        a case on the segment's result. The proof uses only commuting
        conversions, sum β laws and the empty-initial law.
      - `chain_equiv'`: by induction, the compiled block's packed dispatch
        is the #7913 batched phase chain of the segments.
      - `chainGraph_equiv_batch'`: so the compiled one-block graph is
        natively that batched loop, which #7888 splits into one request per
        step.
    - *Hypotheses that survive*: typing (`Body.inline0`, `chainGraphW`),
      the one-request phase witnesses (`SegChain.steps'`), and enumeration
      intermediates (`SegChain.pchain_enum'`). The `steps'` lemma needs a
      fully visible signature and an inhabited exit packet.
    - *Simulation vs derivable equivalence*: the converse transfers only
      along the derivable equivalence. Equal observations with a normal form
      would not give `AbortEquiv`.
    - *Converses*: `chainGraph_regionValidity_iff_obs` compares two such
      graphs, with enumeration head parameters and intermediates and
      entries running to fixed values. Their compiled regions are
      repaired-valid iff their flat runs have equal typed weak observations
      under every total choice. `oneRequest_chainGraph_regionValidity_iff_obs`
      gives the same iff between a syntactic one-request-block graph, with
      any number of blocks, and a single-block chain.
    - *Regression*
      ([`one_two_valid`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Inline/Example/Thms.lean)):
      - a block polling up to twice per iteration inlines to the written
        `twoBlock`, which is not a one-request block;
      - its iff against the split two-block graph is instantiated
        (`splitTwo_two_iff`);
      - against polling once, the observations are computed without a
        validity premise (`one_two_obs'`), so the regions are valid.
    - *Excluded*: multi-block graphs whose blocks make several requests,
      hand-off of more than one variable, silent or divergent blocks, mixed
      pure signatures, non-enumeration states, captures, and RTL validity or
      refinement.
    One inlined row may also sit in an otherwise arbitrary graph
    ([`rowGraph_regionValidity_iff_obs`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/InlineRow/Thms.lean)).
    A `RowChain` types row `0` as request segments.
    - Intermediate segments continue or exit, and `Flat.inlineAt` relabels
      their exits in order into the graph's exits.
    - The last segment is an ordinary block, which may jump to any row.
    - The other rows are arbitrary for the equivalence and one-request
      blocks for the converse.

    *Derivable normalization* (`rowGraph_equiv_split'`): the compiled graph
    is natively (LetIter `Equiv`) the phase-split loop on
    `((C + A) + M₁) + … + M_k`. Here `C` packs the other rows, `A` is row
    `0`'s phase `0`, and `M_j` its later phases. The proof combines:
    - the body split (`graphBody_split'`);
    - the row's batched chain (`inlineAt_equiv'`, `row_equiv'`);
    - uniformity along the swap of the packed state (`iter_swap'`);
    - post-composing the last phase (`post_batch'`);
    - #7888's passive-dispatcher chain splitting.

    Typing, ordered exits, the one-request phase witnesses
    (`RowChain.steps'`) and enumeration survive. The converse moves only
    along this derivable equivalence, not along a run simulation.

    *Regression*
    ([`twoRow_one_valid`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/InlineRow/Example/Thms.lean)):
    - In a two-row graph, row `0` polls twice and then jumps to row `1`;
      row `1` polls and jumps back.
    - Row `0` is not a one-request block.
    - The iff is instantiated against its three-block split normal form
      (`twoRow_threeSplit_iff`).
    - Against one poll per iteration, the observations are computed without
      a validity premise, so the regions are valid.

    The packed-state permutation is now available
    ([`permute_equiv'`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Permute/Thms.lean)).
    `FiniteCFG.permute π` reindexes rows: row `j` is old row `π j`, and
    every jump to old row `i`, from the entry or a block, is relabeled to
    `π⁻¹ i`. Exits are fixed, so ordered exits stay fixed.
    - The compiled graph is natively (LetIter `Equiv`) the compiled permuted
      graph. The proof is uniformity along the typed bijection of state
      injections (`permTm`), which sends injection `i` to injection `π⁻¹ i`.
    - Post-composing a block with that bijection gives the relabeled block
      (`relabel_equiv`), by commuting conversions and case-tree selection.
    - Both compiled bodies become one case tree, so no observation is used.
      `permute_valid` gives region validity against the permuted graph.
    - Relabeling keeps one-request blocks one-request and inlined rows
      inlined (`RowChain.relabel`, `code_relabel'`), with one-request
      segments and enumeration intermediates.

    An inlined row `j` therefore splits at any position after the
    transposition `(0 j)` (`rowGraph_equiv_split_at'`), and
    `rowGraph_regionValidity_iff_obs_at` is its converse.

    *Regression*
    ([`swapRow_one_valid`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Permute/Example/Thms.lean)):
    - `swapRow` is `twoRow` with its rows transposed. The inlined row is now
      row `1`, and both the entry and row `0` jump to it.
    - The nonzero-row iff is instantiated (`swapRow_one_iff`).
    - Validity against `twoRow` follows from the permutation alone, and
      against one poll per iteration by composing with `twoRow_one_valid`.

    The split loop is reified back into a flat graph
    ([`uninline0_equiv'`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Uninline/Thms.lean)).
    When row `0` inlines a continuation `K` after its first segment `s`,
    `g.uninline0 s K` is the graph with one fresh row:
    - row `0` holds `s`, continuing to the fresh last row;
    - the fresh row holds `K`;
    - every other row and the entry are reindexed (`Flat.reindex`).

    Old jumps to row `0` reach the first phase, and exit `j` stays exit `j`.
    The compiled graph is natively (LetIter `Equiv`) the reified graph. The
    proof goes from #8050's split loop by uniformity along the pure
    regrouping of the packed state `(C + A) + M` into the new rows. Each
    leaf of the square is a commuting-conversion lemma:
    - swap then regroup is the inclusion of old rows;
    - the inclusion reindexes blocks;
    - the first phase is placed as a block;
    - the new case tree selects rows.

    One-request blocks stay one-request (`oneRequestBlock_reindex'`), and
    untouched inlined rows stay inlined (`RowChain.reindex`,
    `code_reindex'`). `validity_congr'` and `obs_congr'` move validity and
    observations along the step.

    *Regression*
    ([`twoInl_one_iff`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Uninline/Example/Thms.lean)):
    - `twoInl` has two inlined two-poll rows that jump to each other.
    - Reifying row `0` leaves row `1` inlined, and `twoInl_reified_valid`
      holds by the step alone.
    - #8060's nonzero-row converse on the reified graph, moved back along the
      step, gives the converse for `twoInl` against one poll per iteration.
      Its observations are not computed.

    Certified graphs iterate the step to a normal form
    ([`normalize'`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Cert/Thms.lean)).
    A `CertGraph` gives every row a `RowChain` certificate whose inlined code
    is the row's block. Each certificate's segments are one-request with
    enumeration intermediates. The row's depth is its number of pending
    splits (`mids.length`), and `pending` sums the depths.
    - Permutation relabels every certificate and keeps `pending`
      (`pending_permute'`).
    - `step` applies `uninline0` at row `0`. The first phase has depth `0`,
      the fresh row carries the tail, and every other certificate is
      reindexed unchanged. So `pending` drops by exactly one
      (`pending_step'`).
    - `progress'` first moves any positive-depth row to row `0` by #8060.
    - Induction on `pending` gives a derivably equivalent certified graph
      with nothing pending, all of whose blocks are one-request blocks.

    For closed certified graphs with entries jumping to a row with
    operation-free arguments, and a fully visible signature,
    `certified_regionValidity_iff_obs` says repaired validity holds iff
    observations are equal under every total choice. Validity and
    observations move along the normalizations (LetIter `Equiv`, not a run
    simulation), and #7939's syntactic converse closes the normal forms.

    *Regression*
    ([`threeG_one_iff`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Cert/Example/Thms.lean)):
    - `threeRow` is one row with three polling segments (`pending = 2`).
    - Its first step leaves row `0` one-request and a fresh row of depth
      `1`.
    - The converse is instantiated against one poll per iteration.
    - It is also instantiated for #8082's `twoInl` (`pending = 2`, now by the
      certified theorem), and for the three-segment graph against `twoInl`.
    - No observations are computed.

    Silent or divergent blocks, mixed pure signatures, captures and native RTL
    validity stay outside these theorems.

    Certified graphs extend to read-only captures
    ([`ocertified_regionValidity_iff_obs`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/OpenCert/Thms.lean)).
    - **Capture-aware inlining.** In an open row certificate (`ORowChain`),
      segments are typed over the captures and the segment's input.
      `Flat.inlineC` inlines a tail that reads the captures directly, with the
      capture substitution weakened under every binder.
    - **Commutation** (`inlineC_bsubst'`). Specializing inlined code is the
      closed inlining of the specialized parts. So a specialized certificate
      certifies the specialized block (`ORowChain.spec_code'`).
    - **Transport.** Depth, one-request segments and enumeration
      intermediates carry over, and every block keeps its newest parameter.
      For a valuation `ρ` of enumeration captures, `OCertGraph.spec` is a
      closed certified graph with the same `pending`, the same ordered
      exits, and an operation-free entry.
    - **Normalization per valuation** (`spec_normalize'`). The substituted
      compiled graph is natively equivalent to a one-request normal form, by
      #8095's normalization and #7975's compiler commutation.
    - **Open converse.** Repaired validity holds iff observations are equal
      for every total choice and every valuation. Per valuation, #7975's
      observation bridge feeds #8095's certified converse, and #7965's
      `regionValidity_of_valuations` concludes.

    *Regression*
    ([`capG_split_valid'`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/OpenCert/Example/Thms.lean)):
    - `capG`'s inlined row has a second segment that reads a capture
      `b : unit + unit` (as `bv 6` after inlining) and jumps to row `1` or
      back to row `0`.
    - At every valuation, its specialized progress step is exactly the
      specialized hand-split graph.
    - So `capG` is valid against the split form by derivation alone, and
      their observations agree under every total choice and valuation.

    Captures are read-only SSA values, not writable RTL registers; silent
    blocks and mixed signatures stay excluded.

    *Silent rows, by derivation*
    ([`Silent/Thms`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Silent/Thms.lean)).
    A row is silent when its block is operation-free.
    - **Entry inlining** (`inlineEntry_equiv'`): any row `j` can be
      inlined into the entry, so every `br j a` becomes `let x := a; block j`.
      The proof is a LetIter `Equiv`: one `fixpoint` unfolding at the known
      state, `iterBind`, commuting conversions, and row selection from the
      dispatch tree. Blocks and ordered exits are unchanged.
    - **Ranking** (`inlineEntries_noSilent'`): under a silent ranking
      (silent rows jump only to silent rows of strictly smaller rank, so
      there are no silent cycles), inlining every silent row once in
      decreasing rank leaves an entry that jumps to no silent row. Its
      first targets are the next visible requests or exits.
    - **Dead rows** (`embed_equiv'`): a graph is equivalent to any graph it
      embeds into along a row map. This uses uniformity along `injTm σ`,
      and the square holds row by row through `reindex_equiv`.
      `silentPrefix_equiv` composes this with entry inlining.

    *Regression*
    ([`silG_chain`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Silent/Example/Thms.lean)):
    - The entry reaches a silent forwarding row (`br 1 (inl ())`), then a
      silent pure case, then the visible polling row.
    - Silence, the ranking and the inlined entry are checked by `decide`
      and `rfl`.
    - The graph is equivalent to the one-block polling graph by derivation,
      hence repaired-valid against it, with equal observations by soundness.

    *Audit of #6422/#6453.*
    - Those results live in the Paper rewrite closure with the opt-in
      `WithPhaseUniformity` scheme. They are replays in that theory, not
      derivations of the current LetIter `Equiv`, which has `fixpoint`,
      `naturality`, `codiagonal`, `iterBind` and `uniformity`.
    - #6422 showed that the old prefix observation forgets a request's
      operand when every reply diverges. Two first requests with different
      queries then look the same.
    - #6453 replaced it with operand-sensitive observations.
    - The current `RawChoice.obs` records a pending request with its typed
      argument (`TObs.pend`), so it does not have that defect.
    - The silent-row results here use no observation at all.

    *Rows reached mid-loop*
    ([`Forward/Thms`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Forward/Thms.lean)).
    `inlineRowAll_equiv'`: a row that does not jump to itself can be inlined
    at every jump to it, in the entry and in every block. This is a LetIter
    `Equiv`.
    - **Codiagonal split.** The compiled loop is a nested loop. Its inner
      body runs a block and sends row `j` back into the inner loop, and
      sends every other row and exit out (`codiagonal`, plus packed-sum eta).
    - **Inner loop.** `fixpoint` turns the inner loop into a route map on
      each block. Re-entering at `j` runs row `j` once and leaves, because
      row `j` never takes its own route branch.
    - **Leaves.** The route map pushes into every jump by commuting
      conversions.
    - Afterwards nothing jumps to the row (`inlineRowAll_dead'`), so
      `embed_equiv'` drops it. One-request blocks stay one-request
      (`oneRequestBlock_inlineRow'`).
    - Lists of rows are eliminated in turn while each row lacks a self-jump
      (`NoSelfAlong`, decidable). A ranked silent list satisfies this.
    - A self-looping row is an infinite silent cycle. One-shot inlining
      cannot remove it; that needs a separate law, not run simulation.

    *Regression*
    ([`fwdG_small'`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Forward/Example/Thms.lean)):
    - A visible `query(inl ())` sends its reply to a silent row.
    - The silent row routes `inl` to the next `query` with operand `inr ()`,
      and `inr` to exit `1` of two ordered exits.
    - Eliminating the silent row gives a two-row graph of one-request
      blocks, by derivation. The two are repaired-valid, with equal
      operand-recording observations.

    *Closed silent components*
    ([`Collapse/Thms`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Collapse/Thms.lean)).
    `collapse_equiv'` covers a component `C` whose rows are operation-free,
    jump only inside `C`, and reach no exit.
    - It collapses `C` to a canonical `unit` self-loop `spin`
      (`br spin ()`). Rows outside `C` are relabeled.
    - A jump `br c a` into `C` becomes `let _ := a; br spin ()`, so its
      operand is still evaluated. Ordered exits are kept.
    - The equivalence is LetIter `uniformity` along the pure state quotient
      `qTm`, which sends every state of `C` to `spin`.
    - The square holds row by row. Outside `C`, the quotient after a block
      is the collapsed block. Inside `C`, every leaf is
      `let _ := a; br spin ()` with a pure `a`; pure lets drop by `letBeta`,
      and a pure case with equal branches is reduced by a derived law from
      `bindLetCase`, `caseEta` and `letBeta`.
    - No observation premise and no Paper equation are used. Since `C`
      reaches no exit, divergence is not identified with return.

    *Regression*
    ([`twoG_small'`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Collapse/Example/Thms.lean)):
    - a singleton silent row that flips its `unit + unit` state forever, and
      a two-row silent cycle;
    - each is reached from a `query` reply whose sibling reply takes exit
      `1` of two;
    - each collapses to `spin` by derivation, keeping the request operand
      and the exit, and is repaired-valid against its collapse.

    *State-dependent silent routing*
    ([`Expand/Thms`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Expand/Thms.lean)).
    `expand_equiv'` splits a row whose parameter has type `B + C` into
    rows `jL : B` and `jR : C`.
    - Rows `jL` and `jR` run the block on `inl x` and on `inr x`.
    - A jump `br j a` becomes `let x := a; case x { br jL _ } { br jR _ }`,
      so the operand is evaluated once and exit ordinals are kept.
    - The equivalence is `uniformity` along the typed state map that cases
      on `j`'s payload. Rows other than `j` follow by a leaf lemma, using
      `inr_case`. Row `j` follows by a derived coprod eta law (`caseEta`,
      `bindLetCase`, `letBeta`), and expansion commutes with substitution.
    - Repeated splits give one `unit` row per state.
    - `graphTm_block_congr'` replaces blocks by natively equivalent ones, so
      each specialized block reduces to its exact destination.
    - Then #8140 eliminates the escaping states and #8146 collapses closed
      spins.

    *Regression*
    ([`esc_classified'`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Expand/Example/Thms.lean)):
    - A `query(inl ())` reply reaches a silent row whose state `inl`
      escapes through exit `1` and whose state `inr` spins.
    - Expansion, normalization by `caseBeta`/`letBeta`, and #8140's
      elimination give the classified program: on `inl` exit with `()`, on
      `inr` enter the canonical spin.
    - The spin row is a closed silent component.
    - Validity and equal observations follow; no observation is assumed.

    *The finite silent-orbit classifier*
    ([`Classify/Thms`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Classify/Thms.lean)).
    The input interface (`SilentFwd`) has silent rows that are `unit` rows
    whose block is one jump with an operation-free payload. #8152's block
    normalization produces it.
    - Forwarding is a finite functional graph (`fwdNext`, `iterNext`).
      `iterNext_forever'` is the pigeonhole step: `n` forwards that still
      land on a silent row imply forwarding forever. So each silent row
      either terminates within `n` forwards or diverges (`diverges`).
    - The diverging rows are closed under forwarding and form a closed
      silent component (`diverges_closed'`). `classify_equiv'` collapses
      them in place to one canonical spin (`FiniteCFG.collapseSelf`, typed
      by `Witness.collapseSelf`), using #8146.
    - `collapse_of_noTarget'`: only jumps into the component change, so
      visible operands, payloads and ordered exits stay exact.
    - Terminating rows never jump to themselves (`terminating_noSelf'`), so
      #8140 inlines and deletes them. A whole terminating set's
      `NoSelfAlong` side condition is checked on examples in this slice.

    *Regression*
    ([`cyc_classified'`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Classify/Example/Thms.lean)):
    - A `query(inr ())` reply reaches a transient silent row that leads into
      a two-row silent cycle. The other reply reaches a silent row that
      exits through exit `1` of two.
    - The solver computes the classification. Collapse, then #8140
      inlining, then dropping dead rows give: query, then the canonical spin
      on `inl`, or exit `1` on `inr`.
    - Validity and equal observations follow; no observation is assumed.

    *Generic farthest-first deletion*
    ([`Delete/Thms`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Delete/Thms.lean)).
    `FiniteCFG.classified g silent spin` is defined for any graph in forwarding
    form.
    - It inlines every terminating silent row with #8140, in
      `deletionOrder`: by non-increasing distance to the terminal
      (`termRank`). It then collapses the diverging rows to the canonical
      spin with #8146.
    - Why each inlining is a #8140 step:
      - a remaining terminating row that jumps to the row being deleted
        would have a rank one higher (`termRank_next'`), so it was already
        deleted;
      - a diverging row cannot jump to it, because diverging rows are
        closed under forwarding;
      - the inlined code jumps only to a lower-rank row, a visible row or an
        ordered exit.
    - `deletion_invariant'` collects the result:
      - the whole order meets `NoSelfAlong`;
      - remaining silent blocks are unchanged;
      - every terminating row is dead in the entry and in every block;
      - one-request blocks stay one-request.
    - `classified_equiv'` is a LetIter `Equiv` derivation, with no
      observation premise. `classified_valid` gives repaired region validity
      against the generic typing witness `Witness.classified`.
    - Exact final destinations:
      - `deleted_redirect'`: the deleted graph is the original with each jump
        `br r a` into a terminating row replaced by `let x := a; c[x]`,
        where `c` is that row's final code (`deletedCode`). Every other jump
        is unchanged, including each ordered exit's ordinal and payload.
      - `deleted_terminating_targets'`: that final code reaches only visible
        rows or ordered exits.
      - `classified_targets'`: the entry and visible blocks jump only to
        visible rows or to `spin`.
      - `classified_oneRequest'`: originally visible one-request blocks stay
        one-request.

    *Regressions*
    ([`Delete/Example/Thms`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Delete/Example/Thms.lean)):
    - **A two-row terminating chain beside a spin** (`chain_block'`).
      Ranks `2` and `1` order the chain `1 → 2 → exit₁`. Row `2` is also
      entered directly from a visible row. The classified graph is computed
      exactly, with the query operands and exit `1` kept and the spin
      entered through `let _ := (); br 3 ()`. Validity and equal
      observations follow from the derivation.
    - **#8156's regression generically** (`cyc_generic'`): the classifier
      reproduces `cycFinal`.
    - **Composed with #8152** (`esc_generic'`): state expansion and
      normalization of `escG`, then the generic classifier.

    Not covered: automatic extraction of the forwarding interface from
    arbitrary source syntax.

    *The observational converse with a canonical spin*
    ([`Spin/Thms`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Spin/Thms.lean)).
    - **Audit.** #7930's inversion separated an exit from a continuation by
      the pending first request that every one-request iteration exhibits.
      A spin state has no such request, so that argument does not cover it
      as stated. In `CObs` the three behaviors are still distinct:
      - a pending request `c` with no reply is `(error c, 1)`, with its
        operand;
      - an immediate return is `(ok b, 1)`;
      - silent divergence has no outcome at all (`iter_silent'`, from the
        least fixed point).

      The raw observations record exactly these outcomes.
    - **Loops** (`oneStepS`): each state either makes one visible request,
      or is silent and moves within a closed silent set (`SilentClosed`).
      - `oneStepS_inversion'`: equal outcomes give equal request options and
        reply-wise matching exits or continuations. A silent continuation is
        matched only by a silent one.
      - `iter_abortEquiv_of_obsRuns_oneStepS`: #7930's constructed quotient
        extended to silent states. The silent states form one class, and
        the loop equation is derived by contextual uniformity
        (`iter_abortEquiv_of_obsQuotient`), not by rewriting with equal runs.
    - **Graphs** (`SpinRows`): visible rows make one request; silent rows are
      operation-free jumps to silent rows, such as a canonical spin
      `br spin ()`. The other conditions are closed, enumeration
      parameters, a direct entry and a fully visible signature.
      - `graphBody_oneStepS'`: the compiled loop body runs as `oneStepS`.
      - `Witness.regionValidity_iff_obs_spin` (and `_syntactic`): native
        region validity holds iff the typed weak observations agree under
        every total choice.
      - `Witness.region_pending_iff`: the region records the pending first
        request exactly when the entry block's run does.
      - `Witness.not_regionValidity_of_pending`: rejects a pair whose entry
        requests differ.
      - `Witness.region_obs_silent`: a region that enters a silent row
        observes nothing.
    - *Regression*
      ([`Spin/Example/Thms`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Spin/Example/Thms.lean)):
      - #8156's `cycFinal` (query, then spin or exit `1`) satisfies the
        syntactic hypotheses, and the converse is instantiated against its
        `inl ()`-operand variant.
      - The variant is rejected (`cyc_opL_invalid'`).
      - A program that spins at once observes nothing, so it is not
        equivalent to a pending request followed by the spin
        (`cyc_spin_invalid'`).
    - Not covered:
      - silent transients, and dead rows that have not been pruned (see
        below);
      - captures and non-enumeration states;
      - mixed signatures with declared-pure primitives;
      - extracting the row classification from arbitrary source syntax;
      - RTL.

    *Classification, pruning and the converse, end to end*
    ([`Prune/Thms`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Prune/Thms.lean),
    [`Prune/Pipeline/Thms`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Prune/Pipeline/Thms.lean)).
    - **Generic pruning.** `restrictFlat keep f h` renames every jump of `f`
      to the retained rows' new indices.
      - It takes a proof `h` that every target is retained, so deleted rows
        receive no meaning or value.
      - Payloads and the ordered exit list are unchanged.
      - `prune_equiv'` is #8131's dead-row extension theorem: uniformity
        along the pure inclusion of retained rows.
    - **Classified graphs.** `retained` keeps the visible rows, plus the
      chosen spin when it diverges. `hspin` requires the chosen spin to
      diverge whenever some row diverges.
      - The classification's exact targets prove that the entry and every
        retained block jump only to retained rows (`classified_keep_entry'`,
        `classified_keep_block'`).
      - With no diverging row the classification is the deletion
        (`classified_eq_deleted'`), so no spin row is kept.
      - `FiniteCFG.pruned` lies in #8177's syntactic fragment
        (`pruned_rows'`).
    - **End to end** (`Witness.regionValidity_iff_obs_classified`). For two
      original graphs, native region validity holds iff the typed weak
      observations agree under every total choice. The hypotheses are:
      - forwarding form (`SilentFwd`);
      - every visible row a `oneRequestBlock`;
      - enumeration parameters;
      - a visible entry;
      - a fully visible signature.

      Observations move to the pruned graphs by soundness. #8177's converse
      gives validity there, which returns along the same derivations.
    - #8177's graph lemmas gain `Witness.region_exit_one_iff`: one exchange
      then an exit is observed exactly when the entry block's run makes it.
    - *Regression*
      ([`Prune/Example/Thms`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Prune/Example/Thms.lean)):
      - #8152's state-dependent `escG` is expanded, normalized, classified
        and pruned to `escP`: the request, then exit `1` (the second ordered
        exit) on `inl`, or the spin on `inr`.
      - A variant `escNormX` exits through exit `0` on `inr`; it prunes to a
        one-row table with no spin.
      - `esc_x_iff'` states the converse from the original `escG`.
      - `esc_x_invalid'` rejects the pair. After the `inr` reply `escG`
        never exits, and the variant does.
    - Not covered:
      - automatic source certificate extraction;
      - captures;
      - mixed signatures;
      - RTL.

    *The classified converse with read-only enumeration captures*
    ([`Capture/Thms`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Capture/Thms.lean)).
    - **Route** (#8104). Each capture valuation gives a closed specialized
      graph. #7975's `obs_specialize'` moves observations there, and
      #8186's end-to-end converse closes it. Compiler commutation and
      #7965's `regionValidity_of_valuations` reflect the per-valuation
      derivations back.
    - **Audit.**
      - A silent row that routes on a capture, such as
        `case κ { br spin () } { exit₁ () }`, is in forwarding form only
        after specialization and `caseBeta`.
        `Witness.regionValidity_iff_obs_capture` therefore takes, for every
        valuation, a closed certificate (`ClassCert`: forwarding form, spin
        choice, one-request visible rows, enumeration rows and a visible
        entry) and a LetIter derivation from the specialized graph to it.
      - When the silent rows do not read captures, specialization keeps
        every certificate, and each specialized graph certifies itself
        (`Witness.regionValidity_iff_obs_capture_stable`).
      - Effects, exact operands and ordered exits are unchanged.
    - *Regression*
      ([`Capture/Example/Thms`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Capture/Example/Thms.lean)):
      - In `capG`, after `query(inl ())` a capture `κ` selects the spin
        (`inl`) or the second ordered exit (`inr`).
      - `capG'` makes the opposite selection inside its visible row.
      - Both are certified per valuation (`cap_certified`), and the
        converse is instantiated (`cap_iff'`).
      - The pair is rejected at `κ = inl` (`cap_invalid'`).
    - Not covered:
      - writable captures;
      - native RTL refinement.

      The RTL composition follows below.

    *Capture-branch forwarding rows and the compiled RTL iff*
    ([`Branch/Thms`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Branch/Thms.lean),
    [`NamedFlat/Branch/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Branch/Thms.lean)).
    - **SSA.** A silent row may be a tree of `case` on a capture with unit
      jumps at the leaves (`fwdTree`).
      - Specialization makes every scrutinee a constructor
        (`branchSpec_bsubst'`, with sum-typed captures).
      - `pick_norm'` derives each such row equal to its selected unit jump,
        by `caseBeta` and `letBeta`.
      - `cert_of_branch'` then builds #8195's per-valuation certificate and
        derivation from checks on the open graph.
      - `region_obs_branchNorm'`: the observations at a valuation are those
        of the normalized table.
    - **RTL source** (`BranchTable`).
      - Forwarding rows are checked on source syntax: `fwdSrc` covers
        `case κ x {…} y {…}` and `br L ()`, with captures not shadowed.
        `fwdTree_term'` carries the check through the elaborator.
      - The typing witness is computed by `Body.check?`; no SSA witness is
        written by hand.
      - Visible rows are checked one-request on the elaboration. The spin
        choice is evaluated per valuation.
    - **The iff** (`compiledRegionValidity_iff_choiceObs_branch`). For two
      such tables with distinct, sum-typed, read-only captures and a fully
      visible signature, compiled region validity holds iff the actual
      mutable RTL runs have equal typed weak observations under every total
      choice, capture valuation and matching initial stores.
    - **Audit.** #8115's `choiceRun_eq_captures` equates whole interaction
      trees, so pending requests, silent divergence and returns transfer
      independently of termination. Stores matter only at the read-only
      captures.
    - *Regression*
      ([`NamedFlat/Branch/Example/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Branch/Example/Thms.lean)):
      - `spinR` runs `r := query(κ)`, then a silent row that branches on
        `κ`. On `inl` it enters a two-row silent cycle; on `inr` it takes
        the second ordered exit.
      - It is compared with `retR`, which returns after the same request.
      - Both are accepted and read-only, and both are certified from
        source, so the iff is instantiated (`spin_ret_iff'`).
      - The pair is rejected (`spin_ret_invalid'`), so some actual mutable
        runs disagree (`spin_ret_choiceObs_ne'`).
    - Not covered:
      - writable captures;
      - extracting row classifications from arbitrary RTL source;
      - native RTL validity or refinement.

    *A writable register through versioned packets*
    ([`NamedFlat/Mutable/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Thms.lean)).
    - **Existing infrastructure.** `CFG.Cyclic.Versioning.compile` already
      threads every read register through the packets of internal jumps:
      - reads use the current version;
      - each write installs a new version once;
      - external exits keep their payload.
      `Versioning.run_commutes` holds in any lawful Elgot monad, including
      the weak ITree model.
    - **The bridge** (`mutable_run_tree`). For a table accepted by
      `NamedFlat.compile`, the actual mutable RTL run is the elaborated
      region's run, at any environment that holds the initial store at the
      input names.
      - A writable register is initialized from the RTL store, as an input
        name.
      - It is carried along every internal jump as a typed block-parameter
        field, and is not reset between blocks.
      - It needs no read-only condition. Registers are names, so there is no
        aliasing.
    - **What returns expose.**
      - `mutable_run_tree`: `obs` drops the final store, so the register is
        internal, as in #8202.
      - `mutable_run_tree_liveOut`: `LiveOut.attach fields` reads chosen
        registers into each exit payload, and the elaboration runs the
        original table and projects its actual final store.
    - *Regression*
      ([`NamedFlat/Mutable/Example/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Example/Thms.lean)).
      `loopR` runs `y := query(r); r := y`. It then leaves through the
      second ordered exit on `y = 0`, or jumps back otherwise.
      - `r` is not read-only (`not_readOnly'`).
      - The versioned compilation is accepted and typed: every row
        parameter is `unit × (num × unit)`.
      - The actual mutable RTL run is its region run.
      - The stale compilation (`elaborateCaptures`, which treats `r` as a
        read-only capture) is also accepted, and its run is the lexical run
        that restarts every visit from the initial store.
      - From `r = 7`, after the reply `3`, the mutable run asks `query 3`
        but the stale run asks `query 7` (`mut_ne_stale'`). So the two
        compilations have different runs (`bridge_and_separation'`).
    - Not covered:
      - The compiled-validity iff for writable registers. The versioned rows
        unpack packets before their request and branch, so they need new
        source certificates.
      - General aliasing.
      - Arbitrary graph extraction.
      - Native RTL refinement.

    *Compiled validity of one internal writable register*
    ([`Reparam/Thms`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Reparam/Thms.lean),
    [`NamedFlat/Mutable/Valid/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Valid/Thms.lean)).
    - **Packing, audited.** The versioned entry packs the register's initial
      store value into the packet. Each row has parameter type
      `unit × (T × unit)` (a `unit` argument and the one-register packet).
      It unpacks the packet with operation-free `let₂`, requests at the
      current version, and carries the new version on every backedge.
    - **Finite parameter normalization** (`reparam_equiv'`). Every row of a
      closed flat graph can be reparameterized along operation-free terms
      `enc k : R k ⊢ R₂ k` and `dec k : R₂ k ⊢ R k` with a derivable
      retraction `dec ∘ enc ≡ id`.
      - The new row decodes its parameter. Every jump into it encodes its
        operand once. Exits keep their ordinals and payloads.
      - The graphs are LetIter `Equiv`, by uniformity along the encoding
        state map; the square plumbing of #8186's expansion is abstracted
        row by row.
      - `packRet'`: the packet `unit × (T × unit)` retracts onto `T`, by
        `pairEta`, `unitEta`, commuting conversions and `letBeta`. A
        product is never read as a sum.
    - **Prefixed one-request rows.** `prefixOneRequest` allows operation-free
      `let₁`/`let₂` bindings before `let₁ (op f x) k`. Such a row runs as one
      exchange (`Witness.block_phaseOneStep_prefix'`), and decoded rows keep
      the shape (`prefixOneRequest_reparam_block'`).
    - **The open converse** (`Witness.regionValidity_iff_obs_reparam`). With
      enumeration captures, prefixed rows and row retractions onto
      enumerations, repaired region validity holds iff region observations
      agree under every total choice and valuation. Per valuation, the
      specialized graph is reparameterized, its entry argument encoded, and
      #7926's semantic converse applied.
    - **RTL** (`compiledRegionValidity_iff_choiceObs_register`,
      `RegTable.compiledRegionValidity_iff_choiceObs`). Consider one internal
      register `r` of enumeration type, `unit` block arguments, a fully
      visible signature, and a dropped final store. Compiled region
      validity of two versioned elaborations holds iff the actual mutable
      RTL runs have equal typed weak observations, for every total choice,
      initial value of `r`, and stores holding it.
      - `choiceRun_eq_versioned'` lowers the mutable run to the versioned
        region (#8209 with #7950's lift).
      - `RegTable` supplies every SSA hypothesis by decidable checks on the
        compiler's output: acceptance, `Body.check?` typing, prefixed rows,
        and the entry jump.
    - *Regression*
      ([`NamedFlat/Mutable/Valid/Example/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Valid/Example/Thms.lean)).
      `loopR` runs `y := query(r); r := y`. It leaves through the second
      ordered exit on `inl`, and jumps back on `inr`. `staleR` omits the
      write.
      - The compiler's output is checked exactly (`loopR_accepted'`).
      - Both tables are source-checked, and the iff is instantiated
        (`loop_stale_iff'`).
      - From `r = inl ()`, after the reply `inr ()`, the actual mutable run
        of `loopR` asks `query(inr ())` and `staleR` asks `query(inl ())`
        (`loop_ne_stale'`). The versioned regions differ too
        (`loopG_ne_staleG'`).
      - **Rejection through the iff** (`loop_stale_invalid'`). The bounded
        witness is one completed event `query(inl ()) ↦ inr ()`, then a
        pending `query(inr ())`. It is a typed weak observation of `loopR`
        but not of `staleR`, under any choice from matching Boolean stores
        (`choiceObs_loop_ne_stale'`). The reusable inversion is in
        [`RawChoice/Observe/Next/Thms`](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/RawChoice/Observe/Next/Thms.lean):
        - a tree starting with request `f a` has only the pending call
          `⟨f, a⟩` with no events (`obs_vis_pending_iff`);
        - a history whose first event is `⟨f, a, y⟩` is that event before a
          history of the continuation at `⌜y⌝` (`obs_vis_next_iff`);
        - so the next pending call after one exchange is determined
          (`obs_vis_next_pending_iff`), and different next requests give
          different observations (`obs_ne_of_next_pending`).
    - **Source transport**
      ([`NamedFlat/Mutable/Source/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Source/Thms.lean)).
      `RegSource source r` is the checked source-side witness. Its layout
      assumptions are explicit:
      - every block is `y := f(a); β` with call-free `β` (one visible
        request, then pure writes, returns, branches and backedges);
      - the register support is exactly `[r]`;
      - `r` is no block parameter;
      - the entry is `br L ()`.

      Then, for every accepted source:
      - every versioned row is a prefixed one-request block
        (`versioned_prefixOneRequestBlocks'`, `compile_prefixOneRequest'`).
        `version` keeps call-freeness and the `let1`/`let2`/terminator
        shape, `unpack` adds only `let2` reads, and elaboration maps
        call-free operands to operation-free terms;
      - the versioned entry is `br L ((), (r₀, ()))`, and it elaborates to a
        row jump with argument `((), (bv 0, ()))` (`versioned_entry'`,
        `compile_entry'`);
      - `RegSource.compiledRegionValidity_iff_choiceObs` needs only the
        rows' `Body.check?` typing on the compiled tables.

      The written `loopR` and the unwritten `staleR` are both `RegSource`s
      ([`Source/Example/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Source/Example/Thms.lean)).
    - **Typing preservation**
      ([`NamedFlat/Typed/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Typed/Thms.lean),
      [`Mutable/Typed/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Typed/Thms.lean)).
      `bodyTyped jump Γ β` types an RTL body under the registers definitely
      initialized at each point (`Γ : V → Option (Ty α)`).
      - Values are inferable: variables, `unit` and pairs. An operand is a
        value or a primitive on one. Injections carry no annotation and are
        outside the fragment.
      - Jumps are checked by a label condition (`labelJump`) or by a packet
        condition (`packJump`).
      - Elaboration (`body_typed'`): if the name map agrees with the SSA
        context (`Agree`), a typed body elaborates to a typed `Body`.
        Binders shadow, the newest at slot `0` (`agree_bind'`).
      - Versioning (`body_version_typed'`): a source typed with packet
        jumps versions to a body typed with label jumps, under any context
        holding each register at its current version (`VAgree`).
        - Version updates keep this (`vagree_set'`). No freshness is
          needed.
        - Packed arguments on backedges have the packet type when the packed
          registers are initialized (`packTyOf_pack'`).
      - `regTyped`: every block types under `p : unit, r : T`, with packet
        jumps to the versioner's destinations.
        - `compile_block_typed'`: each versioned row of a typed `RegSource`
          has a typed `Body` at `unit × (T × unit)`.
        - `RegSource.compiledRegionValidity_iff_choiceObs_typed`: the
          compiled iff with no checker run.
      - Tests (`Mutable/Typed/Example/Thms`): `loopR` and `staleR` are
        typed, and the iff follows from the sources. `injR`, which writes
        `r := inl ()`, is not typed.
    - **Checked injection writes**
      ([`Mutable/Check/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Check/Thms.lean)).
      - `NamedFlat.operand` now elaborates `inl v` and `inr v` to
        unannotated SSA injections; `abort` stays rejected. Every
        simulation and structural proof over `operand` gained the injection
        case.
        - Erasure, the `Part` semantics, instruction maps, renaming and
          versioned reverse reads cover it directly.
        - The public structural admission is for program compilers that emit
          no injections, now stated explicitly (`code_noInj`).
      - `opCheck Γ expected o`: a raw injection is accepted only against a
        known expected sum `A + B`, with its payload synthesizing `A` (or
        `B`). It never synthesizes its own type.
      - `bodyTypedD decl` checks every `let1 x o` against `decl x`.
        `regTypedD` declares the register `r : T`, and takes explicit
        annotations for any other binder initialized by an injection.
      - Preservation: `opCheck_typed'`, `body_typedD'`, and
        `body_version_typedD'`, where versioned binders inherit
        `(x, n) ↦ decl x`.
      - `RegSource.compiledRegionValidity_iff_choiceObs_checked`: the
        compiled iff with the direct witness. #8242's `regTyped` theorem is
        kept.
      - Tests
        ([`Mutable/Check/Example/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Check/Example/Thms.lean)):
        - `injR` (`r := inl ()`) compiles exactly to `injG`, checks from the
          source, and instantiates the iff against `loopR`;
        - `r := inl y`, with `y : unit + unit`, is rejected against the left
          summand `unit`;
        - a fresh `t := inl ()` needs an annotation;
        - synthesis alone still rejects `injR`.
    - **Finite packet normalization**
      ([`Reparam/Norm/Thms`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Reparam/Norm/Thms.lean)),
      the first slice for several registers.
      - A `Retract pe A B` is the data `reparam_equiv'` needs:
        operation-free `enc` and `dec`, their typings, and a derivable
        `dec ∘ enc ≡ id`. Retractions are proved in substitution form, since
        pure bindings substitute (`letBeta`).
      - The kit:
        - `refl` and `trans`;
        - `unitL : unit × X ⇄ X`;
        - `prodR`, on the right factor;
        - `sumC`, on both summands;
        - `distrib : (A + B) × C ⇄ A × C + B × C`.
      - `rowNorm_nonempty'`: for register types built from `unit` and `+`,
        the row type `unit × (T₁ × (… × (Tₖ × unit)))` retracts onto the
        enumeration `enumL Ts`, with products distributed over sums
        (`isEnum_enumL'`).
      - `twoBool_norm`: two Booleans normalize to
        `(unit + unit) + (unit + unit)`.
      - `empty` register types are excluded.
    - **Several internal registers**
      ([`Mutable/Regs/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Regs/Thms.lean)).
      - Fragment (`RegsSource source regs`):
        - a fixed ordered layout `regs = [(r₁, T₁), …, (rₖ, Tₖ)]` of
          pairwise distinct registers, equal to the versioner's register
          support;
        - no block parameter is a register;
        - `unit` block arguments and fully visible one-request rows;
        - the final store is dropped.
      - Packing and unpacking:
        - The entry packs every initial value in layout order
          (`versioned_entry_regs'`). First-match lookup resolves the
          distinct captures `(rᵢ, 0)` to slots `i`
          (`compile_entry_regs'`).
        - A row unpacks the registers one `let₂` at a time, and every use
          then reads its own register at its current version.
        - Every jump packs all current values, including registers the
          block does not write (`packJump`).
      - Typing: `regsTypedD` checks writes and injections against the
        declared register types. Every row of a typed source then has a
        typed `Body` at `unit × (T₁ × (… × (Tₖ × unit)))`
        (`compile_block_typedRegs'`).
      - `RegsSource.compiledRegionValidity_iff_choiceObs`: the row type is
        normalized to a finite enumeration by `rowNorm_nonempty'`, and the
        open converse is applied with the `k` initial values as captures.
        Then compiled validity holds iff the actual mutable RTL runs have
        equal typed weak observations, for every total choice, every
        initial valuation, and stores holding it at the registers.
        Register types must be built from `unit` and `+`.
      - Tests
        ([`Mutable/Regs/Example/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Regs/Example/Thms.lean)):
        - The signature has one request
          `query : (unit + unit) × (unit + unit) → unit + unit`, which
          reads both registers `a` and `b`.
        - `twoR` writes the reply to `a` and loops, preserving `b`.
          `staleTwoR` omits the write.
        - Both compile exactly to explicit versioned graphs, check from the
          sources, and instantiate the iff.
        - From `a = inl ()`, `b = inr ()`, the reply `inr ()` makes `twoR`
          ask `query((inr (), inr ()))` next, while `staleTwoR` asks
          `query((inl (), inr ()))` (`choiceObs_two_ne_stale'`).
        - Through the iff, the pair is not compiled-valid
          (`two_stale_invalid'`).
    - **Finite block arguments**
      ([`Mutable/Args/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Args/Thms.lean)).
      - Fragment (`ArgsSource source regs p`):
        - each label `ℓ` has an argument type `ptys ℓ`, built from `unit`
          and `+`;
        - every block's formal is the same name `p`, and `p` is not a
          register. The versioner counts a formal that a body reads as a
          register of every other block, so a shared formal is what keeps
          the packet layout the same at every label;
        - the register support without `p` is the fixed ordered layout
          `regs`;
        - rows are fully visible one-request rows, and the final store is
          dropped;
        - the entry is the fixed literal `br L ()` with `ptys L = unit`.
          An entry argument read from outside would need an
          external-context API and is not covered.
      - The true packets: row `ℓ` reads
        `ptys ℓ × (T₁ × (… × (Tₖ × unit)))` (`argsR`). The argument and the
        registers are separate packet components, so each is preserved
        independently.
      - Transport:
        - `compile_entry_args'`: the entry jumps to the entry label's row
          with `()` and the captured initial values;
        - `compile_block_typedArgs'`: every row of an `argsTypedD` source has
          a typed `Body` at its own label's row type. A jump `br ℓ' a`
          checks `a : ptys ℓ'` and packs all current register values.
      - Normalization (`argNorm_nonempty'`, in `Reparam/Norm/Thms`):
        `P × packL Ts` retracts onto `P ⊗ enumL Ts`, with the product
        distributed over the argument's sums.
      - `ArgsSource.compiledRegionValidity_iff_choiceObs`: the open converse
        with per-row retractions. Compiled validity holds iff the actual
        mutable RTL runs have equal typed weak observations.
      - `obs_vis_cancel` (in `RawChoice/Observe/Next/Thms`): equal
        observations after a common first request stay equal at every
        typed reply. So a separation at a later exchange lifts through a
        common prefix.
      - Tests
        ([`Mutable/Args/Example/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Args/Example/Thms.lean)):
        - Block `A` takes `p : unit` and block `B` takes
          `p : unit + unit`. There is one Boolean register `a`.
        - `A` requests `qa(a)`, writes `a := inl ()`, and passes the reply
          to `B`. `B` requests `qb((p, a))` and loops with the new reply.
          `staleArgR` loops with the old `p`.
        - Both sources compile exactly to explicit versioned graphs and
          check from the sources. Typing `B` at `unit` is rejected.
        - From `a = inl ()`, both runs ask `qa(inl ())`, then
          `qb((inr (), inl ()))`. After the reply `inl ()`, `argR` asks
          `qb((inl (), inl ()))` and `staleArgR` asks
          `qb((inr (), inl ()))` (`choiceObs_arg_ne_stale'`).
        - Through the iff, the pair is not compiled-valid
          (`arg_stale_invalid'`).
    - **External entry arguments**
      ([`Mutable/Args/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Args/Thms.lean)).
      - `EntrySource source regs p`: the entry is `br L p`. It reads the
        initial value of the shared formal `p`, an external input of type
        `ptys L`, which may be any finite enumeration.
        - The inputs are `p` first, then the registers (`entryIns`).
        - Since `p` is the formal, it is in no packet: one input slot,
          independent of the registers. Any other entry name would become
          a register of every block.
      - `versioned_entry_ext'`, `compile_entry_ext'`: the versioned entry
        carries `((p, 0), (r₁, …))`, the chosen argument with the initial
        register tuple. It elaborates to `(bv 0, (bv 1, (…, (bv k, ()))))`.
      - `EntrySource.compiledRegionValidity_iff_choiceObs`: compiled
        validity holds iff the actual mutable runs have equal typed weak
        observations, for every entry value and initial register values,
        and stores holding them at `p` and the registers.
      - The layout assumptions are now `ArgsLayout`, shared by `ArgsSource`
        and `EntrySource`. Both iffs are instances of one core over a list of
        inputs and a typed operation-free entry jump. So the `br L ()` API is
        the core at inputs `regs`, with its statement unchanged.
        - Rows are typed for any inputs (`compile_block_typedArgsN'`), since
          they read only their own parameter.
      - Tests
        ([`Mutable/Args/Entry/Example/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Args/Entry/Example/Thms.lean)):
        - The entry is `br A p`, with `p : unit + unit`, and the register is
          `a : unit + unit`.
        - `A` requests `qa(a)`, reading only the register, and forwards `p`
          to `B`. `B` requests `qb((p, a))`. `resetR` resets `p := inl ()`
          in `A` before forwarding; the write is rejected without a declared
          type.
        - Both compile exactly to explicit graphs, check from the sources,
          and instantiate the iff.
        - From `p = inr ()`, `a = inl ()`, both runs ask `qa(inl ())`. After
          the reply `inr ()`, `entryR` asks `qb((inr (), inl ()))` and
          `resetR` asks `qb((inl (), inl ()))` (`choiceObs_entry_ne_reset'`).
        - Through the iff, the reset is not compiled-valid
          (`entry_reset_invalid'`).
    - **Selected live-outs**
      ([`Mutable/Args/Live/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Args/Live/Thms.lean)).
      This composes #8209's live-out payloads with the external-entry iff.
      - `fields : K → List (V × Ty α)` selects ordered typed registers per
        exit; a common selection is `fun _ => sel`.
        - The exposed signature `liveD` keeps every exit index and gives
          exit `i` the type `D i × (T₁ × (… × (Tₘ × unit)))`.
        - The original payload and the register tuple are separate
          components.
      - The live-out table is `LiveOut.attach`: each exit `br k v` becomes
        `br k (v, (x₁, …))`.
      - `LiveSource` states the layout and the entry `br L p` on the source.
        `LiveSource.toEntry` transports them to the live-out table:
        - one-request rows (`oneRequestBlocks_attach'`);
        - the same rows, labels and formals (`mem_attach'`);
        - the same entry.

        The register support is that of the live-out table: a selected
        register that the source only writes is still an input.
      - `choiceObs_attach'`: the live-out table's observations are
        `choiceObsLive`, the original mutable run with each exit payload
        projected to the original payload and the selected final values
        (`LiveOut.run_project`).
        - The final store is dropped.
        - `obs_project_congr'`: unselected registers are not observed.
      - `LiveSource.compiledRegionValidity_iff_choiceObsLive`: compiled
        validity of the live-out tables iff equal live-out observations, for
        every entry value, initial register values and matching stores.
      - The typing certificate is `argsTypedD` on the live-out table at the
        exposed signature, or it is derived from the source (below).
      - `obs_ne_of_next_ret` (in `RawChoice/Observe/Next/Thms`): runs with
        the same first request that return different typed values after the
        same reply have different observations.
      - Tests
        ([`Mutable/Args/Live/Example/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Args/Live/Example/Thms.lean)):
        - The entry argument is `p : unit + unit`, and the registers are `b`
          and `a`. The selection is `a`.
        - All three tables request `q((p, (b, a)))` and exit through `X`
          with `()`:
          - `liveR` writes the reply to `a`;
          - `keepR` does not write;
          - `bR` writes the reply to both `a` and `b`.
        - `live_keep_invalid'`: from all inputs `inl ()` and the reply
          `inr ()`, the final `a` differs, so `liveR` and `keepR` are not
          compiled-valid with the live-out.
        - `live_keep_drop_valid'`: with the final store dropped, they are
          compiled-valid.
        - `live_b_valid'`: `liveR` and `bR` differ only in the unselected
          `b` and are compiled-valid with the live-out.
    - **Live-out typing from the source**
      ([`Mutable/Args/Live/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Args/Live/Thms.lean)).
      - The exit invariant `liveInvD` threads the path environment through
        `let`, `let₂` and `case` as the typing checker does. At each external
        exit `ℓ` it requires every selected register to be definitely
        initialized with its declared exposed type:
        `packTyOf Γ (names ℓ) = some (T₁ × (… × (Tₘ × unit)))`.
      - `LiveSource.attach_typed'` derives the live-out table's typing at the
        exposed signature without rechecking the transformed table. It needs:
        - a typed source (`argsTypedD` at the original signature);
        - the exit invariant;
        - `hsupp`: the source's register support is already `regs`, in the
          live-out table's order.
      - The derivation:
        - `valTy_reads'`: the record has the packet type;
        - `bodyTypedD_attach'`: typing an attached body is exactly typing the
          source body with the exit check lifted to `A × R`;
        - `argsLabelTy_eq'`: label types depend only on labels.
      - `LiveSource.compiledRegionValidity_iff_choiceObsLive_src` is the iff
        with these source certificates.
      - Tests:
        - `live_typed'`, `keep_typed'` and `b_typed'` in `Live/Example` are
          now derived from the sources.
        - [`Live/Inv/Example/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Args/Live/Inv/Example/Thms.lean)
          has two exits, `X` selecting `a` and `Y` selecting `b`.
          - `multiR` reaches both and types from source; the compiled iff
            against `okR` follows from the source certificates.
          - `wrongR` rebinds `a := ()` before `X`, so the invariant rejects
            it. The source itself is typed, and the live-out table indeed
            does not type.
          - `okR` makes the same rebinding before `Y`, which does not observe
            `a`, and is accepted.
    - **Ranked silent forwarding rows**
      ([`Mutable/Args/Silent/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Args/Silent/Thms.lean)).
      - Flat layer
        ([`Reparam/Silent/Thms`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Reparam/Silent/Thms.lean)):
        - Every row is silent (operation-free) or prefixed one-request.
          Silent rows may carry any parameter type and unpack it.
        - The termination certificate is #8131's `SilentRank`: silent rows
          jump only to visible rows, exits, or silent rows of strictly
          smaller rank. A silent cycle has no ranking.
        - `silent_contract_equiv'`: inlining the silent rows everywhere,
          highest rank first (`silentOrder`), is a LetIter derivation
          (#8167's `inlineRowsAll_equiv'`).
        - `silent_contract'`: afterwards no visible row and not the entry
          jumps to a silent row, and visible rows stay prefixed one-request.
          The proof (`contract_aux`) is an invariant over the inlining list:
          a row still to inline is unchanged, and every inlined row is dead.
        - `Witness.regionValidity_iff_obs_reparam_silent`: the
          reparameterized open converse with ranked silent rows. Per
          valuation the specialized graph is contracted, pruned (#8186's
          `prune_equiv'`) and reparameterized into a closed one-request
          certificate.
      - RTL layer:
        - `SilentSource source regs p rank` is #8306's shape (`ArgsShape`,
          now split from `ArgsLayout`), with blocks that are visible
          one-request or call-free, a source ranking, and a visible entry
          `br L p`.
        - The transport:
          - `compileBlock_targets'`: versioned rows keep their jump labels;
          - `body_targets'`: elaborated targets come from source labels;
          - `compileBlock_callFree'`: silent rows stay call-free;
          - `compile_rows'`, `compile_rank'`: the row classification and the
            ranking hold on the compiled graph.
        - `SilentSource.contract_equiv`: the derivable contraction of the
          compiled graph, per valuation.
        - `SilentSource.choiceObs_contract`: the actual mutable
          observations are those of the contracted graph.
        - `SilentSource.compiledRegionValidity_iff_choiceObs`: the compiled
          iff with silent rows, for every entry value and initial register
          values. The final store is dropped.
      - Tests
        ([`Mutable/Args/Silent/Example/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Args/Silent/Example/Thms.lean)):
        - `A` requests `q((p, a))` and writes `a := y`, then branches to the
          exit `X` or to `S1`.
        - `S1` (`t := (p, p); (u, v) := t; br S2 u`) and `S2` (`br B p`)
          are silent, with ranks 2 and 1.
        - `B` requests `q((p, a))` and leaves through `Y`.
        - The compiled iff covers both ordered exits.
        - `silent_contract'`: the two silent hops contract derivably.
        - From `p = a = inl ()` and the reply `inr ()`, both runs pass `S1`
          and `S2` with no event. `silentR` then asks
          `q((inl (), inr ()))`, and `staleR` (no write) asks
          `q((inl (), inl ()))` with the stale forwarded packet.
        - Through the iff, the pair is not compiled-valid
          (`silent_stale_invalid'`).
    - **A ranked silent entry row**
      ([`Mutable/Args/SilentEntry/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Args/SilentEntry/Thms.lean)).
      - The SSA converse still needs a direct entry jump to a visible row,
        so the silent prefix is removed derivably for each valuation (flat
        layer:
        [`Reparam/SilentEntry/Thms`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Reparam/SilentEntry/Thms.lean)).
        - Entry certificate: the entry is value code (operands built from
          variables, `unit`, pairs and injections) and jumps only to rows.
          It reaches silent rows only inside a set `E` of value-code,
          rows-only silent rows closed under silent targets.
        - `entry_aux`: through the ranked contraction the entry stays value
          code and rows-only.
        - `entry_norm'`: a closed, typed, value-code, rows-only entry is
          derivably one jump `br i v` to a row, by `letBeta`, `pairBeta`
          and `caseBetaL`/`caseBetaR` on constructor values.
        - `entry_equiv'` replaces the entry.
        - `silent_entry_contract'`: the contraction with the normalized
          entry.
        - `Witness.regionValidity_iff_obs_reparam_silentEntry`: the open
          converse.
      - RTL layer:
        - `SilentEntrySource` is `SilentSource` whose entry `br L p` may
          jump to a silent block.
        - The entry rows `E` are call-free, jump only to block labels, and
          reach silent blocks only inside `E`.
        - Elaborated call-free code is value code (`body_valCode'`).
          Code that jumps only to block labels jumps only to rows
          (`body_rowsOnly'`). So the compiled graph meets the certificate
          (`compile_entryRows'`, `SilentEntrySource.entry_cert'`).
        - `SilentEntrySource.contract_entry`: per valuation, the compiled
          graph is derivably entered by one jump to a visible block.
        - `SilentEntrySource.compiledRegionValidity_iff_choiceObs`: the
          compiled iff, for every entry value and initial register values.
      - Restriction: on every path the silent entry prefix must reach a
        visible block. A pure branch to an ordered exit is excluded here.
        The next item lifts this restriction.
      - `obs_ne_of_first` (in `RawChoice/Observe/Next/Thms`): different
        first requests give different observations.
      - Tests
        ([`Mutable/Args/SilentEntry/Example/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Args/SilentEntry/Example/Thms.lean)):
        - The entry `br S0 p` jumps to the silent `S0`:
          `t := (p, p); (u, w) := t; a := u; case w { br A p } { br B p }`.
        - `A` and `B` request `q((p, a))` and exit through `X` and `Y`.
        - `entry_contract'`: the silent entry contracts derivably.
        - From `p = inr ()` and `a = inl ()`, `entryR`'s first request is
          `q((inr (), inr ()))`. `staleR`, without the write, asks
          `q((inr (), inl ()))`.
        - So dropping the silent write is not compiled-valid
          (`entry_stale_invalid'`).
    - **A silent entry that may exit immediately**
      ([`Mutable/Args/SilentExit/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Args/SilentExit/Thms.lean)).
      - Flat layer
        ([`Reparam/SilentExit/Thms`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Reparam/SilentExit/Thms.lean)):
        - `entry_normX'`: a closed, typed, value-code entry is derivably
          one jump `br i v`. The target `i` is either a row the entry
          already reached or an ordered exit. The payload `v` is a value
          typed at `i`.
        - The zero-request root is landed first:
          - `exit_graph_equiv'`: a graph entered by `br e v` with `e` an
            ordered exit is derivably `injL e v`. Its rows are unused.
          - `exit_graph_no_pending'`: its observations contain no pending
            request.
          - `exit_graph_complete'`: two such graphs with equal observations
            under every total choice are `AbortEquiv`. Over a fully visible
            signature, equal observations force equal labels and payloads.
          - `visible_pending'`: a graph entered by a jump to a visible
            one-request row has a pending observation under every total
            choice.
        - `Witness.regionValidity_iff_obs_reparam_silentExit`: the open
          converse. Per valuation, after substitution and contraction, each
          side normalizes to a typed jump to a visible row or to an
          external exit with its original payload.
          - visible / visible: #8344's converse.
          - exit / exit: completeness by the zero-request root.
          - exit / visible: under the trivially total choice the
            observations differ (no pending request on one side, a pending
            request on the other). The validity direction is impossible by
            soundness.
          - No synthetic requests are added, and divergence is never
            identified with an exit.
      - RTL layer:
        - `SilentExitSource` is `SilentEntrySource` without the condition
          that entry rows jump only to block labels.
        - `compile_entryRowsX'`, `SilentExitSource.entry_cert'`: the
          compiled entry and entry rows are value code.
        - `SilentExitSource.compiledRegionValidity_iff_choiceObs`: the
          compiled iff with immediate exits. It holds for every entry
          value of the finite argument type and every initial register
          packet.
      - Tests
        ([`Mutable/Args/SilentExit/Example/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Args/SilentExit/Example/Thms.lean)):
        - `S0(p): t := (p, p); (u, w) := t; a := u; case w { br A p } { br X w }`,
          and `A(p): z := q((p, a)); br Y z`. Both exits carry a Boolean.
        - `choiceObs_visible'`: on `p = inl ()` the run reaches `A` and can
          stop pending on `q((inl (), inl ()))`.
        - `choiceObs_immediate'`: on `p = inr ()` the run's only
          observation is exit `X` with `inr ()`, with no request.
        - `labelR` exits through `Y`. `payloadR` exits through `X` with
          the annotated constant `c := inl ()`. Both meet the fragment and
          instantiate the iff (`exit_label_iff'`, `exit_payload_iff'`).
        - Neither change is compiled-valid (`exit_label_invalid'`,
          `exit_payload_invalid'`).
        - The earlier visible-entry examples (`Args`, `Entry`, `Live`,
          `Live/Inv`, `Silent`, `SilentEntry`) still build unchanged.
    - **Selected live-outs with ranked silent rows**
      ([`Mutable/Args/LiveSilent/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Args/LiveSilent/Thms.lean)).
      - Composes #8322's source-typed selected live-outs with #8357's ranked
        silent rows, including a silent entry that exits immediately.
      - `LiveSilentSource` is `SilentExitSource` stated on the source, with
        the register support read off the live-out table
        `attach names source`.
      - The attachment preserves the silent fragment
        (`LiveSilentSource.toAttach'`):
        - the live-out reads are values, so they add no request and keep
          every jump target (`targets_attachBody'`), label and formal;
        - so the ranking (`attach_rank'`), pure-entry admissibility and the
          entry (`attach_entryRows'`) hold on the live-out table;
        - so does #8357's value-code prefix certificate on the compiled
          table (`attach_entry_cert'`). An exit of a silent row carries a
          record of variables.
      - Typing: `attach_typed_of'` generalizes #8322's derivation to any
        shared-formal source whose supports equal `regs`.
        `LiveSilentSource.attach_typed'` and `compiled_hasType'` derive the
        live-out table's typing and the compiled region typing from:
        - `argsTypedD` at the original signature;
        - `liveInvD`;
        - the **same-layout premise** `hsupp`: the source's own support is
          already `regs`, in the live-out table's order.

        The transformed table is never rechecked.
        `SilentExitSource.compiled_hasType'` is the same fact without
        live-outs.
      - `LiveSilentSource.compiledRegionValidity_iff_choiceObsLive`:
        - compiled validity of the live-out tables iff the original mutable
          runs have equal `choiceObsLive`;
        - this holds for every total choice, entry value of the finite
          type, initial register packet and matching stores;
        - each exit observes its original payload and exactly the final
          values it selects.
      - Tests
        ([`Mutable/Args/LiveSilent/Example/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Args/LiveSilent/Example/Thms.lean)):
        - The tables:
          - `S0(p): case p { br A p } { br S1 p }`
          - `S1(p): a := p; br X p`
          - `A(p): z := q((p, a)); br Y z`

          `staleR` drops the silent write in `S1`. `X` selects `a`.
        - With live-outs: from `p = inr ()` and `a = inl ()`, both runs exit
          through `X` with no request. They expose `a = inr ()` and
          `a = inl ()`, so the pair is not compiled-valid
          (`write_stale_live_invalid'`).
        - With the store dropped: the observations are equal on every input
          (`choiceObs_write_stale'`). The same programs are compiled-valid
          for every compiled graph and typing (`write_stale_valid'`).
        - Both typings exist (`write_stale_typed'`,
          `write_stale_live_typed'`), so neither claim is vacuous.
    - **Live-outs when attachment permutes the register layout**
      ([`Mutable/Args/LivePerm/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Args/LivePerm/Thms.lean)).
      - This lifts the order part of the same-layout premise `hsupp`. The
        source is typed in its own layout `regsS`, which is a permutation of
        the live-out table's layout `regs` (`regsS.Perm regs`): the same
        names and declared types. That happens when an exit's live-out read
        moves a register's last free read.
      - Explicit packet permutations:
        - `permIdx L L'` maps positions, keeping name and type
          (`getElem_permIdx'`). `permIdx L L'` and `permIdx L' L` are
          inverse (`permIdx_permIdx'`).
        - `permEnv` reads an entry packet in the other layout. The two
          directions are inverse (`permEnv_permEnv'`).
      - Entry packets line up:
        - a store matches a packet iff it matches the permuted packet
          (`storeMatches_permEnv'`);
        - so quantifying over entry packets and matching stores is
          layout-independent (`forall_storeMatches_perm'`).
      - Typed transport by name:
        - a packet is typed at a layout iff each register has its declared
          type, so packet typing is permutation-invariant
          (`packTyOf_perm'`);
        - lookups, declarations, contexts and the exit invariant ignore the
          order (`lookup_perm'`, `liveInvD_perm'`);
        - `attach_typed_perm'` types the live-out table in layout `regs`
          from the source typed in `regsS`. The transformed table is not
          rechecked.
      - Per-label typed rows line up: row `j` of the live-out table has the
        source's label (`compile_attach_labels'`), and its packet component
        `i` is source component `permIdx regs regsS i`
        (`argsR_attach_perm'`).
      - `LiveSilentSource.compiledRegionValidity_iff_choiceObsLive_perm` is
        #8365's iff with ranked silent rows and per-exit live-outs. It
        needs only:
        - `hsuppS`: the source's support is `regsS`;
        - each source layout is a permutation of `regs`.

        `…_permS` states the iff with entry packets in the source's own
        layout. Observations are read by name, each selected tuple keeps
        its declared order, and the exit signature `liveD` is unchanged.
      - Tests
        ([`Mutable/Args/LivePerm/Example/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Args/LivePerm/Example/Thms.lean)):
        - The tables:
          - `S0(p): case p { br A p } { br X p }`
          - `A(p): z := q((a, b)); br Y z`

          `X` selects `b` and `Y` selects `a`.
        - The support lists registers by their last free read. So the source
          support is `a, b`, while the live-out table's is `b, a` because
          `Y`'s read of `a` comes last. The positions are genuinely reversed
          (`perm_suppA'`, `perm_positions'`), and #8365's premise fails
          (`perm_not_same_layout'`).
        - `wrongR` swaps `a` and `b` in the silent entry. From `p = inr ()`,
          `a = inl ()`, `b = inr ()`, both runs exit through `X` at once.
          They expose `b = inr ()` and `b = inl ()`, so the pair is not
          compiled-valid (`perm_wrong_invalid'`). The typings exist.
    - **Live-out selections that add new registers**
      ([`Mutable/Args/LiveExt/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Args/LiveExt/Thms.lean)).
      - The live-out layout `regs` may now be a permutation of
        `regsS ++ extra`. The new registers `extra` are:
        - selected at some exit;
        - untouched by the source (`Untouched`): no read, write or binder,
          and not a formal;
        - declared with a finite type;
        - each given its own universally quantified initial input slot. No
          default value is invented.
      - Typing by weakening:
        - `bodyTypedD_ext'`: extending the path environment with names a
          body never mentions (`extCtx`) preserves its typing.
        - `attach_typed_ext'` derives the live-out table's typing from the
          source typed in `regsS` and #8322's invariant for the residual
          selection (`oldFields`, the selection without the new
          registers). The transformed table is not rechecked.
        - The side conditions for the new registers at selected exits
          follow, since the source never changes their types.
      - Values by framing:
        - `run_frame'`: for an untouched `x`, a run from a store with
          `x := c` is the run with `x := c` in its result. This uses
          `bodyExec_frame'`, `step_frame'` and `iter_frame'` (ITree
          naturality and uniformity).
        - `choiceRunLive_keeps'`: each exit reads the new registers from a
          final store that still holds their supplied values.
        - `storeMatches_sub'`: projecting the expanded entry packet back to
          the source layout recovers the old initial state.
      - The iff is `LiveSilentSource.compiledRegionValidity_iff_choiceObsLive_ext`,
        with:
        - ranked silent entry rows and immediate exits;
        - per-exit live-outs;
        - layout permutation.

        `…_extS` states it with entry packets in the expanded source layout.
      - Tests
        ([`Mutable/Args/LiveExt/Example/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Args/LiveExt/Example/Thms.lean)):
        - The tables:
          - `S0(p): case p { br A p } { br X p }`
          - `A(p): z := q((p, a)); br Y z`

          `X` selects the new `c`; `Y` selects `a` and `c`.
        - The source support is `a`, and the live-out table's is `a, c`.
          The live-out table is typed by weakening.
        - For every initial `c` the first request is `q((inl (), inl ()))`
          (`request_indep'`). Varying `c` changes the observation
          (`choiceObsLive_c_ne'`).
        - `writeR` writes the reply into `a` and leaves `c` alone. The pair
          is detected through `Y`'s `a` (`choiceObsLive_ext_ne_write'`), so
          `c` is not conflated with `a`.
        - Through the iff, the pair is not compiled-valid
          (`ext_write_invalid'`). The typings exist.
    - **Native ordered refinement: soundness**
      ([`Mutable/Refine/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Refine/Thms.lean)).
      - Existing pieces inspected:
        - LambdaRTL's `Institution.Refinement` is terminating-result
          inclusion in `Part`, with no requests.
        - `OrderedRegionValidity` (#7827 line) is ordered categorical
          validity of native λSSA regions. `denoteRegion_le_of_refinement`
          derives it from a LetIter `Refinement` of the compiled programs.
        - The ordered laws have no bottom, so strict order comes only from
          primitive refinements.
        - There was no native source judgment for mutable RTL.
      - The native judgment `RTLRefines le P Q` is a decidable lockstep
        check:
        - a request `x := f(a)` may refine `x := g(a)` when `le f g`, with
          the same operand and destination register;
        - everything else must be equal: values, injections, aborts,
          binders, branches, jumps, block labels, formals and entry.

        A changed register operand is rejected. The judgment is not defined
        as any validity.
      - `RTLRefines.choiceObs_le` (actual observations): for visible
        one-request rows with a jump entry, `ObsLe le` holds between the
        weak observations of the actual mutable runs, for every choice and
        initial store.
        - This is a one-way order: same values, same arguments and replies,
          related labels.
        - The final store is dropped.
        - The proof is a lockstep `LowerSim` simulation and
          `obsLe_of_sim'`, by induction on finite histories.
      - `RTLRefines.orderedRegionValidity` (ordered compiled validity): the
        accepted, typed compilations satisfy
        `OrderedRegionValidity pe (labelRel le)`. The bridge:
        - `RTLRefines.zip'`: one table over related label pairs;
        - `compile_mapOp_erase'`: compilation commutes with relabelling;
        - `refine_lo_hi'`: a LetIter `Refinement` by congruence plus
          primitive steps;
        - then the existing `denoteRegion_le_of_refinement`.
      - Tests
        ([`Mutable/Refine/Example/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Refine/Example/Thms.lean)):
        - The tables:
          - `A(p): z := lo((p, a)); a := z; br B p`
          - `B(p): w := q((p, a)); br X w`

          The order is `lo ≤ hi`, and `hiR` uses `hi`.
        - `loR ⊑ hiR` natively, in observations and in ordered compiled
          validity.
        - The reverse is rejected natively. It also fails on actual
          observations: `hiR`'s pending `hi((inl (), inl ()))` has no match.
          The next item refutes it categorically.
        - A changed operand `lo((a, p))` is rejected.
      - Not covered (completeness):
        - the converses (`ObsLe` or ordered validity implies `RTLRefines`,
          and `ObsLe` implies ordered validity);
        - equational steps inside the native rules;
        - silent rows, silent cycles and live-out combinations.

        The categorical refutation of the reverse inequality is in the
        next item.
    - **From ordered compiled validity to the observation order**
      ([`Mutable/Refine/Extract/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Refine/Extract/Thms.lean)).
      - Inspected first:
        - the ordered trace model `TraceModel` (Kleisli `Tagged`, ordered
          by inclusion);
        - LetCase's directed `lo ⊑ hi` trace model;
        - the powerset `SetModel`;
        - the equational extraction `irun_eq_of_valid`, which instantiates
          validity at Kleisli `CObs`.
      - The separating ordered model reuses the existing class members:
        - Kleisli `CObs`, with `ofTypeModel (CVal α F)` and the choice
          model;
        - `typingCoherent_ofType`, shared tensors and free-code region
          coherence.

        Its order is the lower lifting of an outcome order
        (`LetIter/Categorical/Ordered/Lifted`): same returned value or
        related pending request, and exchanges related one by one.
        `liftedLaws` proves the ordered laws for any `TraceOrder`, as
        `traceLaws` does for inclusion; no axioms are added. The primitive
        steps `labelRel le` hold at every derivation, by typing coherence
        and explicit type casts.
      - Extraction:
        - `Witness.obsLe_of_orderedRegionValidity'` (flat graphs): the
          region inequality moves to the compiled loops through the
          invertible context comparison and exit decoder, then to the
          monadic runs and the region observations.
        - `SilentExitSource.obsLe_of_orderedRegionValidity'` (mutable
          sources, with ranked silent rows): `ObsLe le` holds on the actual
          mutable observations, for every choice, entry packet and matching
          stores. This covers pending stops and exits.
        - `SilentExitSource.not_orderedRegionValidity_of_not_obsLe` is the
          refutation form.
      - Tests
        ([`Mutable/Refine/Extract/Example/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Refine/Extract/Example/Thms.lean)):
        - The compiled `hiR` is not below the compiled `loR`, a strict
          categorical refutation (`hi_lo_not_ordered'`).
        - The wrong-operand `opR`, with operand `lo((a, p))`, is not below
          `hiR` (`op_hi_not_ordered'`). At `p = inl ()`, `a = inr ()` its
          pending request has a different operand.
      - Not claimed:
        - `ObsLe` does not imply the literal lockstep `RTLRefines`, which
          rejects harmless syntactic changes;
        - `ObsLe` implies ordered validity is not proved;
        - source equational saturation, silent cycles and live-out
          combinations are not treated.
    - **Ordered validity from paired-state simulations**
      ([`Mutable/Refine/Paired/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Refine/Paired/Thms.lean)).
      - Inspected first:
        - the finite-state equality converse (`Observe/Quotient`), which
          combines the two loops and quotients equally observed states;
        - #8415's compilation of related-label-pair tables.
      - `orderedRegionValidity_lo_hi'`: any region over related label pairs
        is ordered from its lower reading to its upper reading.
      - `orderedRegionValidity_trans'` and
        `orderedRegionValidity_of_repaired'` compose ordered validity with
        itself and with repaired validity on either side. Over free codes
        every ordered model is region-coherent.
      - `orderedRegionValidity_of_paired'` and
        `orderedRegionValidity_of_pairedTable'`: if `P` is repaired-valid
        against the lower reading of a paired witness, and the upper
        reading against `Q`, then `P ⊑ Q`. The repaired-validity premises
        can come from the existing equality converse, i.e. from equal actual
        observations.
      - `choiceObs_irrelevant'`: over a fully visible signature the choice
        function is never consulted. Weak observations range over every
        reply at every request, so repeated identical requests are answered
        independently, and no assumption on history-dependent choices is
        made.
      - Tests
        ([`Mutable/Refine/Paired/Example/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Refine/Paired/Example/Thms.lean)):
        - `fwdR` differs from `loR` by block labels, block order, and pure
          forwarding inside row `A`. Lockstep rejects `fwdR ⊑ hiR`.
        - `fwdR` and `loR` give the same two-request tree, so the equality
          converse makes them compiled-valid.
        - With the paired table `pairR` (lower reading `loR`, upper reading
          `hiR`), `fwdR ⊑ hiR` holds in ordered compiled validity
          (`fwd_hi_ordered'`). The reverse is refuted categorically
          (`hi_fwd_not_ordered'`).
      - Remaining for observation-order completeness: constructing the
        paired witness from `ObsLe` alone. The local extraction and the
        semantic paired machine are below. Reifying that machine as a
        compiled table is not done.
    - **Local extraction and the canonical paired machine**
      ([`Mutable/Refine/Local/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Refine/Local/Thms.lean)).
      States are the lowered trees of fully visible deterministic request
      machines, at arbitrary states. The observations are finitary: every
      finite history, under every reply. By `choiceObs_irrelevant'` no
      choice is involved.
      - Local extraction from `ObsLe le (obs A t) (obs A t')`:
        - `obsLe_request'`: if `t` requests `f` at a typed operand, then
          `t'` requests some `g` with `le f g` at the same operand. The
          pending observation at the empty history forces this. An exit
          is impossible (`not_obsLe_request_exit'`).
        - `obsLe_exit'`: if `t` exits with `v`, then `t'` exits with `v`.
        - `obsLe_succ'`: the successors at every typed reply are again
          ordered. The proof prefixes the reply and cancels the matched
          exchange. The reply casts along the label's type equations are
          carried by `LabelSig`.
        - `obsLe_vis'`: the converse step.
      - The canonical paired machine:
        - `TypedLowerSim`: typed label-lowering simulations. They have
          equal exits, related requests at the same operand, and related
          successors for every typed reply.
        - `obsLe_iff_typedSim'`: `ObsLe` is the largest such simulation.
          `typedSim_obsLe'` makes `ObsLe ∘ obs` itself the canonical
          instance. `choiceObs_obsLe_iff_typedSim` states the same for actual
          mutable observations.
        - `PReach` is paired reachability. From an ordered pair, take
          related requests at the same operand and the same reply.
          - `preach_obsLe'`: successor closure, i.e. every reachable pair is
            ordered.
          - `preach_left'`, `preach_right'`: the projections are reachable
            on each side.
          - `reach_lift'`: the left projection is onto.
          - `preach_finite'`: finite when both sides are finite.
          - `preach_exit'`, `preach_request'`: paired exits share their
            payload, and paired requests pair related labels at one
            operand.
      - Test: a repeated identical request
        ([`Mutable/Refine/Local/Example/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Refine/Local/Example/Thms.lean)).
        - `firstR` and `lastR` both request `q((p, p))` twice. They exit
          with the first and the second reply, respectively.
        - `choiceObs_rep'` computes both lowered trees.
        - `not_obsLe_rep'`: neither table is below the other. It applies
          `obsLe_succ'` at reply `inl ()` and then `inr ()`, and `obsLe_exit'`
          then forces equal exits.
        - Both directions are refuted in ordered compiled validity
          (`first_last_not_ordered'`, `last_first_not_ordered'`).
        - A model that answers a request as a function of the request alone
          would identify the two tables.
      - The reification is below.
    - **Reifying the paired machine as a table**
      ([`Mutable/Refine/Reify/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Refine/Reify/Thms.lean)).
      - Fragment:
        - a fully visible signature;
        - no registers: the only input is the shared formal `p`, the entry
          argument;
        - entry argument, operands, replies and exit payloads are finite sums
          of units (`IsSum`);
        - the final store is dropped;
        - both tables are in the register-free fragment of the equality
          converse.
      - A finite paired machine (`PMachine`) has nodes that are exits
        (index and typed payload) or requests (related pair `φ`, typed
        operand, successor per typed reply). Its initial state depends on
        the entry argument. `Realizes M rd τ` says the trees `τ` realize it
        at the reading `rd`.
      - `reify` builds a table over `LePair le` with labels `lab : Slot m → K`
        and the shared formal `p`:
        - `dispatch(p)`: a pure exhaustive case tree on the entry argument,
          jumping to `prep (init p)`;
        - `prep i(p)`: call-free code binding the typed constant's injections
          to per-type names `tname T`. It jumps to `req i` with the operand,
          or to the exit label with the payload;
        - `req i(p)`: `p := φ(p)`, the one request, then a pure exhaustive case
          tree on the reply jumping to `prep (s y)`.
      - `choiceObs_reify'`: **the projection theorem**. If `τ` realizes `M`
        at `rd`, the actual observations of the reading `rd` of `reify M`
        are those of `τ (init v)`, at every choice and every store with entry
        argument `v`. The proof runs the table:
        - constants evaluate to their encodings;
        - the case trees select the encoded value's leaf;
        - exits are numbered and packed;
        - the run is a typed-observation simulation in both directions. The
          reply casts along `rd φ`'s type equations are carried by `hrd`.
      - `exists_machine'`: **extraction**. Take an observation-ordered family
        of trees indexed by the entry argument, with finite reachable states
        on both sides and typed-exit-or-request states on the left.
        - It is realized exactly, at `lo` on the left and `hi` on the
          right, by a finite machine.
        - The machine's states are the reachable observation-ordered pairs.
        - Each node comes from #8445's local extraction: the related request
          id and typed operand, or the exit index and payload, plus the
          successor pair per typed reply.
      - Composition:
        - `orderedRegionValidity_of_machine'`: a machine realizing `P`'s
          actual observations at `lo` and `Q`'s at `hi`, whose reified
          readings pass the table checks, gives `P ⊑ Q`. The proof uses the
          equality converse twice, then #8435's paired-table theorem.
        - `realized_of_obsLe'` builds the canonical machine of two tables
          from the observation order at each entry argument, with finite
          and total trees. Observations depend only on the entry argument
          (`choiceObs_entry'`), by the equality converse at reflexivity.
        - `obsLe_of_ordered'` is the converse, from #8429.
        - `ordered_iff_obsLe'`: ordered compiled validity iff the observation
          order at every entry argument. It assumes `ReifyChecked` for every
          machine: some labels and binder names for which both reified
          readings pass `TableChecked` (source shape, sum argument types,
          entry type, typing, compiler acceptance).
      - Quantification: ordered compiled validity is one statement over all
        valuations. The reified table branches on the entry argument, so one
        table serves all of them. The observation order is valuation-wise.
      - Test
        ([`Mutable/Refine/Reify/Example/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Mutable/Refine/Reify/Example/Thms.lean)).
        - `twoR` asks `lo(())` in two blocks. `loopR` asks `hi(())` from one
          block entered twice, counted by its argument through a silent
          entry and a silent row.
        - The lockstep check rejects `twoR ⊑ loopR`.
        - The four-state machine `twoM` branches on the second reply. Its
          reified readings pass every check by `decide`.
        - `twoR ⊑ loopR` holds in ordered compiled validity
          (`two_loop_ordered'`). The reverse is refuted
          (`loop_two_not_ordered'`).
      - Not done:
        - `ReifyChecked` is not proved for every machine. It is a syntactic
          hypothesis about the reifier (shape, typing, compiler acceptance),
          and concrete machines discharge it by `decide`. So the iff is
          conditional on it.
        - Finiteness and totality of the tables' reachable tree states are
          semantic premises, not derived from the table syntax.
        - Registers, non-sum types and unranked silent cycles are outside
          the fragment.

        The literal `RTLRefines` stays separate and incomplete.
    - Not covered:
      - Typing for every `RegSource`: `abort`, and injections whose
        expected type is neither a declared register nor an annotation.
      - `empty` register types and register layouts that differ from the
        versioner's support.
      - Entry arguments under a name other than the shared formal, entry
        bodies other than one jump, and distinct block formals.
      - Silent cycles (no ranking).
      - New live-out registers that the source reads or writes (their
        initial values flow into the source). Untouched new registers are
        handled by `LiveExt`, and reorderings by `LivePerm`.
      - General aliasing and arbitrary graph extraction. Native RTL
        refinement has a soundness layer (`Mutable/Refine`), but no
        completeness.

    Also not covered: pair binders inside silent components, mixed
    pure/effectful signatures, captures and the RTL bridge.
    On the RTL side, `NamedFlat.elaborate` maps a named cyclic RTL table
    whose blocks are `x := f(a); β` with call-free `β`
    (`CFG.oneRequestBlocks`) to a graph whose compiled blocks are all
    syntactic one-request blocks
    ([`elaborate_oneRequest'`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/OneRequest/Thms.lean)).
    A written RTL table elaborates block-for-block to that polling graph
    (`pollRTL3_elaborate`).
    The universe gap between named RTL runs and the choice primitives is
    closed by lifting result values only. Weak-tree translation now commutes
    with sequencing and complete iteration under a result map across
    universes
    ([`Hom.tree_bind_map`, `Hom.tree_iter_map`](../../../Silmaril/Semantics/ITree/Signature/Map/Thms.lean)).
    The cross-universe `Part` iteration law follows from finite runs. Hence
    a region run under `liftPrim ULift.up ULift.down instr` is the lifted
    run (`region_lift'`). Lowering inverts the lift, so equality can be
    tested downstairs (`mapTree_down_up'`, `mapTree_up_injective'`). For a
    packet-closed RTL table accepted by `elaborate` with no captures,
    lowering the actual mutable RTL run gives exactly the elaborated
    graph's region run
    ([`run_lower'`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/ITree/Lift/Thms.lean)).
    Together with the block certificate, this gives a scoped RTL-level
    converse
    ([`compiledRegionValidity_iff_choiceObs`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/OneRequest/Observe/Thms.lean)).
    *Compiled region validity* is repaired validity of the elaborated `.cfg`
    regions; no independent RTL validity is claimed. It holds exactly when
    the actual RTL runs have equal typed weak observations under every total
    choice. The hypotheses are:
    - packet-closed tables over `Type 1` registers and labels;
    - one-request blocks;
    - typed elaborations with enumeration parameters;
    - entries that jump with fixed values;
    - a fully visible signature.

    Regression: two written RTL polling tables, three blocks against one,
    elaborate exactly to the polling graphs and instantiate the converse
    (`rtl3_rtl1_iff`). Their actual RTL runs have equal typed weak
    observations under every total choice (`rtl3_rtl1_choiceObs`). This is
    proved without any validity premise:
    - the compiled loop bodies are computed explicitly;
    - they are reached through the structural `graphTm ≡ loop` equations;
    - the two loops are equated by Elgot uniformity with the phase
      forgotten.

    Hence their compiled regions are valid (`rtl3_rtl1_valid`).
    Captures of enumeration type reduce exactly to closed instances
    ([`abortEquiv_of_valuations`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Instances/Thms.lean)).
    An open `AbortEquiv` over an enumeration context follows from all
    closed valuations. The proof uses only the LetIter laws:
    - unit: `unitEta` and `letBeta`;
    - empty: `emptyInitial`, with the pure `abort x`;
    - sum: `caseEta` and `bindLetCase`, by induction.

    For flat graphs with enumeration captures,
    `Witness.regionValidity_of_valuations` derives native region validity
    from `AbortEquiv` of every closed instance of the compiled programs.
    Not yet stated: that a closed instance is the compiled program of a
    closed graph (commuting capture substitution with `graphTm`), which is
    what would let the closed one-request converse and RTL initial stores
    discharge each instance. Non-enumeration captures are not covered.
    Specializing the captures commutes exactly with compilation
    ([`graphTm_bsubst'`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Specialize/Thms.lean)).
    `FiniteCFG.bsubst` substitutes a graph's captures: the entry at its own
    depth, and each row under its parameter. Labels, block count and exits
    are unchanged. Compiling the result is syntactically equal to
    substituting the compiled graph. The proof is modular: emitters, then
    block weakening and dispatch, then the outer loop.
    For an enumeration valuation, the specialized graph's runs have the
    original graph's typed weak observations at that valuation
    (`obs_specialize'`).
    This upgrades the one-request converse to open graphs with finite
    enumeration captures (`Witness.regionValidity_iff_obs_open`). Region
    validity holds iff the original runs agree at every valuation. The
    hypotheses that survive specialization:
    - one-request blocks;
    - the entry jump;
    - an operation-free entry argument;
    - enumeration block parameters.

    RTL tables with captures reduce to this through matched initial
    stores
    ([`compiledRegionValidity_iff_choiceObs_open`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/OneRequest/Observe/Thms.lean)).
    `run_lower_inputs'` extends the lifted RTL run equation to captures:
    the initial store must hold the lifted environment at every captured
    register. For packet-closed one-request tables with injective,
    enumeration-typed capture registers, compiled region validity holds
    iff, for every valuation, actual RTL runs from stores holding that
    valuation have equal typed weak observations. Packet closure means only
    the entry reads captured registers. Not covered: non-enumeration
    captures, non-injective capture names, and blocks that read captured
    registers.

    Regression with an observable capture
    ([`capture_valid`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/OneRequest/Observe/Capture/Thms.lean)).
    Two written RTL tables, one and two polling blocks, read a
    `unit + unit` capture at the entry and exit with it after any terminal
    reply. They are checked as follows:
    - elaboration, packet closure and block certificates hold by
      evaluation;
    - their actual RTL runs agree at every valuation from matched stores
      (`capture_choiceObs`), proved without a validity premise;
    - their compiled regions are therefore valid.

    `capture_varies` shows the observations differ across capture values,
    so mismatched stores break the equality.
    Blocks may also read captured registers that nothing writes
    ([`run_readOnly_obs`](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Captures/Thms.lean)).
    Suppose no instruction assigns a register of `C`, no block parameter is
    in `C`, and blocks read only their parameter and `C` (`ReadOnly C`).
    Then the actual mutable run projects to the lexical run. The proof
    tracks an invariant on continuations and uses Elgot uniformity along
    the subtype of transfers that hold the captures. `ReadOnly ∅` is
    exactly `PacketClosed` (`readOnly_empty_iff`).

    Blocks that read captures are elaborated by a capture-exposing mode
    ([`elaborateCaptures`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Rows/Defs.lean)).
    The elaborator `elaborateWith` takes each block's row names as an
    explicit parameter.
    - The default `elaborate` hides captures from blocks; it is
      `elaborateWith blockNames` by `rfl`.
    - `elaborateCaptures` binds the block parameter as the newest slot
      (`0`) and capture `i` at slot `i + 1`, the `FiniteCFG` row layout.
      A capture named like the parameter is shadowed by it.
    - With no captures, the two modes agree (`elaborateCaptures_nil'`).

    The results
    ([`Rows/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Rows/Thms.lean))
    are:
    - *Lexical simulation* (`runSSA_tree_captures'`): the lexical RTL run
      is the elaborated weak-tree run whenever the environment holds the
      store at every capture.
    - *Actual mutable runs* (`run_lower_captures'`): under
      `ReadOnly (image captures)`, `run_readOnly_obs` and the universe
      lift give the same equation for the lowered mutable run.
    - *Compiled validity iff*
      (`compiledRegionValidity_iff_choiceObs_blockRead`): this
      generalizes the packet-closed iff to blocks that read captures. It
      needs one-request tables with injective, enumeration-typed, read-only
      captures, enumeration parameters, an operation-free entry argument
      and a visible signature. Compiled region validity of the
      capture-exposing elaborations then holds iff actual RTL runs from
      matched stores have equal typed weak observations.

    Regression
    ([`readRA_readRB_iff`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Rows/Example/Thms.lean)):
    two tables, with one and two polling blocks, exit with a captured
    register read inside a block.
    - The default elaborator rejects them (`readRA_elaborate_none'`).
    - The capture-exposing mode yields the written flat graphs.
    - `ReadOnly` holds by evaluation.
    - The iff is instantiated on them (`readRA_readRB_iff`).
    - `read_choiceObs` shows, without a validity premise, that at every
      total choice and capture valuation, the actual mutable runs from
      matched stores have equal typed weak observations. The proof
      lowers through `choiceRun_eq_captures`, specializes the valuation
      so blocks exit with a constant, computes both compiled loops, and
      forgets the block by Elgot uniformity.
    - `read_valid`: their compiled regions are therefore valid, derived
      through the block-read iff.

    *Multi-request RTL blocks*
    ([`compiledRegionValidity_iff_choiceObs_certified`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Rows/Thms.lean)).
    The one-request premise can be replaced by an open SSA certificate
    (#8104) on the capture-exposing elaboration, `O.g.erase = g.erase`.
    Under the same source conditions (distinct, read-only, enumeration
    captures; matched stores at each valuation; a visible signature),
    compiled region validity holds iff the actual mutable RTL runs have
    equal typed weak observations. The certificate supplies the entry,
    row and phase types. The proof composes `choiceRun_eq_captures` with
    `ocertified_regionValidity_iff_obs`.

    Regression
    ([`twoReq_split_choiceObs`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Rows/Cert/Example/Thms.lean)):
    - `twoReqR`'s block `0` makes two requests, `r1 := poll(()); p := r1;
      r2 := poll(())`. It then reads the capture `x` to jump to block `1`
      or back to block `0`, or exits with `p`. The table is not
      one-request.
    - `splitR` is the same program with one request per block.
    - Both are accepted in capture-exposing mode, and both are `ReadOnly`
      by evaluation.
    - Their elaborations carry certificates; in the inlined tail the
      capture is `bv 5`.
    - At every valuation, the certified step is exactly the specialized
      split elaboration. So the compiled regions are valid by derivation,
      and the iff then gives equal observations of the actual RTL runs.
    - The certificate is checked on the elaborated SSA. A source-level RTL
      certificate that elaborates to it is not yet proved.

    *Source row certificates*
    ([`SrcRow/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/SrcRow/Thms.lean),
    [`SrcCert/Thms`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/SrcCert/Thms.lean))
    remove the hand-written SSA certificate.
    - **Source row** (`SrcRow`): written RTL syntax for a chain of
      one-request segments. `last β` is a one-request body.
      `cons r f a p M v rest` is `r := f(a); p := v; rest`: one request,
      then a local move that hands the next segment its state `p`, whose
      type `M` is stated explicitly.
    - **Source check** (`wf`, a Boolean on source syntax): `r`, `p` and
      the parameter are not captures, and each continuation reads only its
      state and the captures.
    - **Typed elaboration** (`toORow`): elaborates and type-checks each
      segment (`Body.check?`, which synthesizes exact derivations), giving
      #8104's `ORowChain`.
    - **Elaboration theorem** (`toORow_code'`): a checked source row's RTL
      body elaborates to exactly that certificate's code.
      - The proof is a renaming lemma for the elaborator (`body_rename'`).
        The continuation elaborated inline, past `r` and the parameter,
        is its own elaboration renamed by `inlineρ`: capture `j` moves from
        slot `j + 1` to slot `j + 3`. That renaming is exactly what
        `Flat.inlineC` applies.
      - The pending count is the source depth (`toORow_depth'`).
      - Segments are one-request, and the stated states are enumerations.
    - **Tables** (`SrcTable`, `OCertGraph.ofSource`): a table `⟨e, b :: bs⟩`
      with one checked source row per block is certified on its own
      elaboration (`cert_g`, by `rfl`), with `pending` the sum of source
      depths.
    - `compiledRegionValidity_iff_choiceObs_source` is #8115's actual-run
      RTL iff, with source certificates.

    Regression
    ([`twoReq_split_choiceObs_source`](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/SrcCert/Example/Thms.lean)):
    - `twoReqR`'s block `0` is the source row
      `cons r1 poll () p (unit + unit) r1 (last tail)`; all other blocks of
      `twoReqR` and `splitR` are `last` rows.
    - `wf` holds by `decide`, and the typed elaborations succeed by `rfl`.
    - The pending counts are `1` and `0`.
    - The inherited iff gives equal observations of the actual mutable RTL
      runs.

    Requests inside `case` arms, and continuations reading other
    registers, are outside the source row shape.

    Writable captures, non-enumeration captures, and native RTL validity or
    refinement are not claimed.
    Still excluded for named RTL tables: silent blocks, multi-request blocks
    without an SSA certificate, mixed pure signatures, non-enumeration
    parameters, RTL equivalence or refinement, and unrestricted CFGs.
    Loop-free runs make boundedly many visible events
    ([`obs_embed_bounded`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Bound/Thms.lean),
    at most `opCount` per outcome). So a program with unboundedly long
    observed histories is not `AbortEquiv` to any loop-free term
    (`not_abortEquiv_embed`) and has no finite-unfolding certificate. This
    holds for the polling loop and the compiled `pollG`
    (`pollLoop_not_finite`, `pollG_not_finite`).
    Loops that do not unfold finitely reflect when an observed one-step
    simulation exists
    ([`iter_abortEquiv_of_obsQuotient`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Simulate/Thms.lean)).
    Take loop-free bodies and pure state maps into a common loop-free
    dispatcher. If each uniformity square (one step then the map, against
    the map then one dispatcher step) and the mapped start states have equal
    raw observations, the loops are `AbortEquiv`. The squares are loop-free,
    so they reflect through the certified fragment, and
    `repaired_uniformity` then derives the loop equation. Regression: a
    polling loop and a parity-tracking polling loop
    (`parity_poll_abortEquiv`), both recurring without bound
    (`pollLoop_pending`, `parityLoop_pending`). The premises are discharged
    by computing single-step runs. Not covered: loops matched only by
    regrouping steps, e.g. polling twice per iteration against once.
    For original flat graphs whose entry jumps to a block, the compiled
    graph is natively one loop
    ([`graphTm_equiv_iter`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Observe/Simulate/Graph/Thms.lean)),
    so an observed common quotient of the compiled loops gives native
    repaired region validity of the `.cfg` regions
    (`Witness.regionValidity_of_obsQuotient`). Regression: `pollG` and a
    parity-tracking polling graph are region-valid
    (`pollG_parityG_regionValidity`). By soundness, the parity graph's
    original run has every pending history of `pollG`
    (`parityG_region_pending`). The state maps are supplied, not derived
    from whole-run observations.
    The converse of `denoteRegion_eq_of_valid` also holds on the original regions
    ([`Witness.regionValidity_iff_valid`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Iter/Graph/RegionValidity/Thms.lean)).
    Over free type codes `Ty α`, the `.cfg` regions of two flat graphs have
    equal `denoteRegion` in every repaired-class model exactly when the
    compiled loops are valid, hence LetIter abort-equivalent. The proof
    cancels the invertible `contextMap` and `unpackLabel`, and gets
    `RegionTypingCoherent` in every model from `RegionTypingCoherent.freeCodes`.
    Graphs with zero blocks (`cfgZero`) are included (`Witness.graphD_denotes_zero`),
    so `loopT_exitT_regionValidity` equates the cyclic `loopT` region with a
    zero-block region that exits at once. For an arbitrary `TypeFormers τ` the
    equivalence is proved only within `RegionTypingCoherent` models
    (`Witness.regionValidity_iff_coherentValidity`). Extending it would need,
    for example, the repaired syntactic model to be `RegionTypingCoherent`.
    Full native syntax (nested CFGs anywhere, any block counts, cross-level
    back edges) is covered by the existing native compiler `SSAIter.encodeRegion`
    ([`encodeRegion_denotes`](../../../Silmaril/SSA/Isotope/Bridge/RegionIter/Thms.lean)):
    for every exactly typed native region, the compiled LetIter program's arrow,
    after `contextMap` and decoded by `decSum`, is a structural `RegionDenotes`
    arrow of the original region. The model is a central-unit strong Elgot Freyd
    model with central transported diagonals, and the result holds without
    `RegionTypingCoherent`. The proof goes by induction on the region, with
    sound emitters and a generic assembly of each CFG binder. Over free type
    codes `Ty α`, two native regions therefore have equal `denoteRegion` in
    every repaired-class model exactly when their compiled programs are
    LetIter abort-equivalent (`encodeRegion_regionValidity_iff_iterAbortEquiv`).
    The regression `Example.nested` has a back edge from an inner CFG to its
    outer block. Its compiled program unfolds by native LetIter equations to
    `inl ()` (`nested_cert`), so it equals the direct exit `br 0 ()`
    natively in every repaired-class model (`nested_regionValidity`).
    The same compiler also preserves raw runs on full native syntax
    ([`runTm_encodeRegion`](../../../Silmaril/SSA/Isotope/Bridge/RegionIter/Run/Thms.lean)).
    For every raw primitive and environment, the LetIter run of
    `encodeRegion r` equals the native interaction run `Interaction.region r`
    with the exit packed, as a weak bisimilarity. The proof is by induction on
    the region, with #7677's uniformity argument at each CFG binder and a
    scope lemma (`region_bind_congr`) for re-emitted nested exits. The older
    `Raw` results `encodeRegion_eval_iff` and `encodeRegion_diverges_iff`
    concern the relational big-step semantics and are not used. Consequently
    (`region_obs_eq_of_regionValidity`), over `Ty α`, native regions valid in
    the repaired class have native runs with equal typed finite histories
    under every total choice-induced primitive (with #7708); reflection is not
    claimed. Regressions: `nested_obs`, and `effNested`, a nested region whose
    inner block calls a primitive and jumps back to the outer block. Its
    native run equals that of `let y = f () in br 0 y` under every primitive
    (`region_effNested`), so their compiled programs have equal raw trees.
    Full native regions also have an institution
    ([`regionInst`, `encodeComorphism`](../../../Silmaril/SSA/Isotope/Bridge/RegionIter/Institution/Thms.lean)).
    Its sentences are equations between typed native regions (nested CFGs
    included). Its models are the coherent region models of `ssaInst`, with
    the same reduct, and the satisfaction condition is the existing
    `denoteRegion_reduct`. `iterInst` has typed LetIter equations, in coherent
    models whose LetIter denotation is typing-coherent; its satisfaction
    condition uses `denote_relabel`. `encodeComorphism` translates sentences by
    `encodeRegion` and models by forgetting LetIter coherence. Its
    satisfaction (`encodeSat_iff`) is #7745's transport, model by model, for a
    fixed `J` with central diagonals. Its naturality is the syntactic
    commutation of compilation with instruction relabelling
    (`encodeRegion_mapInstr`). Regression: `Example.nested_sat` derives the
    nested cross-level equation through the corridor from LetIter soundness
    and the certificate.
    Refinement transfers too, model by model
    ([`denoteRegion_le_iff`](../../../Silmaril/SSA/Isotope/Bridge/RegionIter/Order/Thms.lean)).
    In a computation category with hom preorders and monotone composition
    (the hypothesis form of `LetParIter.Refinement`), native region arrows
    are ordered exactly when the arrows of their compiled programs are. The
    transports are monotone and order-reflecting via `inv (J.map contextMap)`
    and `encSum`. Quantifying over all such orders collapses refinement to
    equality (`le_forall_orders_iff`), so a refinement class must fix the
    order. Composition monotonicity alone does not give soundness of
    syntactic LetIter refinement: that also needs monotone whiskering, case
    and `contextualLoop`, as below.
    Syntactic LetIter refinement is sound in ordered strong Elgot Freyd models
    ([`Ordered.denote_le_of_refinement`](../../../Silmaril/SSA/Isotope/LetIter/Categorical/Ordered/Thms.lean)).
    `Ordered.Laws` fixes the four semantic premises: monotone composition,
    monotone left whiskering, monotone copairing and monotone categorical
    iteration. Monotonicity of `extend`, `bind`, `pair`, `caseWithContext` and
    `contextualLoop` is derived from these, not assumed. Equational soundness
    comes from the existing `denote_equiv_of_coherent_shared_tensor`.
    Through #7827 this gives `denoteRegion_le_of_refinement`: a refinement
    between compiled programs orders the original native regions.
    Completeness is not claimed.
    The laws hold in a concrete non-discrete model: Kleisli `SetM`, ordered by
    pointwise inclusion of result sets, with least-fixed-point iteration
    ([`SetModel.setLaws`](../../../Silmaril/SSA/Isotope/LetIter/Categorical/Ordered/SetModel/Thms.lean)).
    With a coin signature (`flip ()` returns both tags) and the primitive step
    `inl () ⊑ flip ()`, the native regions `br 0 (inl ())` and
    `br 0 (flip ())` satisfy `denoteRegion` `≤` by the transported soundness
    theorem, and the reverse inequality fails
    ([`exitInl_le_exitFlip`, `not_exitFlip_le_exitInl`](../../../Silmaril/SSA/Isotope/Bridge/RegionIter/Order/SetModel/Thms.lean)).
    Refinement also has institutions
    ([`orderedRegionInst`, `orderedEncodeComorphism`](../../../Silmaril/SSA/Isotope/Bridge/RegionIter/Institution/Ordered/Thms.lean)).
    Sentences are inequalities between typed native regions (full syntax) or
    compiled LetIter terms. Each model carries its own chosen hom preorder on
    `C` and a proof of `Ordered.Laws` for it (`HomOrder`); no sentence
    quantifies over all orders on a fixed model. Reducts along signature maps
    restrict instructions and keep the order and laws (`reduct_order`).
    `orderedEncodeComorphism` compiles by `encodeRegion`, and its satisfaction
    condition (`encodeLe_iff`) is #7827's `denoteRegion_le_iff` in the
    model's order. Regression
    ([`Example`](../../../Silmaril/SSA/Isotope/Bridge/RegionIter/Institution/Ordered/Example/Thms.lean)):
    the coin model satisfies `br 0 (inl ()) ⊑ br 0 (flip ())` natively and
    after compilation, and does not satisfy the converse in either. These are
    categorical hom-order institutions. They are separate from the
    undefined-behaviour ordered-algebra and observational institutions.
    Completeness is not claimed.
    Toward completeness
    ([`Ordered.Separation`](../../../Silmaril/SSA/Isotope/LetIter/Categorical/Ordered/Separation/Thms.lean)):
    `Refinement` is incomplete for ordered validity even with no primitive
    refinements. The direct and sequenced aborts of an effectful empty
    scrutinee are equal in every lawful ordered model of the locally small
    coherent class, but no `Refinement` derivation relates them
    (`Counterexample.refinement_incomplete`). Over the empty theory
    `Refinement` is `Equiv`, so the obstruction is the equational base, not the
    order laws. Adding `AbortSequence` to the primitive theory keeps
    refinement sound (`orderedValidity_of_refinement`). For the empty theory
    the repaired relation `AbortEquiv` is complete
    (`abortEquiv_iff_orderedValidity_empty`), via the discrete order
    (`discreteLaws`) and the existing syntactic completeness. This case is
    degenerate: ordered validity with no primitive refinements is equational
    validity.
    For nonempty primitive theories closed under pure substitution, the
    repaired syntactic model is a separating ordered model
    ([`refinement_iff_repairedOrderedValidity`](../../../Silmaril/SSA/Isotope/LetIter/Categorical/Syntactic/AbortSequence/Ordered/Thms.lean)).
    Its quotient homs carry the preorder `repairedOrder pe R`: repaired
    refinement of representatives, well defined since `AbortEquiv` is
    contained in it. All four `Ordered.Laws` hold (`repairedOrder_laws`), from
    the `let₁`, `let₂`, `case` and `iter` congruences applied to the actual
    syntactic operations. The order reflects back to derivations
    (`repairedDenoteInSyntax_le_iff`) through packing and unpacking of the
    bound context. Hence refinement over `R` and `AbortSequence` is exactly
    ordered validity in the coherent model class at the signature universe
    (the class of `RepairedCategoricalValidity`).
    For the coin theory the free order is strict
    ([`OrderedExample.not_flip_le_inl`](../../../Silmaril/SSA/Isotope/LetIter/Categorical/Syntactic/AbortSequence/Ordered/Example/Thms.lean)).
    The composition and packing renamings need the theory to be closed under
    pure substitution (`SubstClosed`).
    The iff also holds for the locally small class with `Type 1` objects
    (`Ordered.OrderedLocallySmallValidity`, which contains Kleisli `SetM`)
    ([`refinement_iff_orderedLocallySmallValidity`](../../../Silmaril/SSA/Isotope/LetIter/Categorical/Syntactic/AbortSequence/Ordered/LocallySmall/Thms.lean)).
    The separating model is lifted along the existing `ULift` model lift.
    The lift has the same homs, so the order is read directly on it.
    Copairing and iteration differ from the original by the coproduct
    comparison, and denotations by an isomorphic context comparison, so the
    laws and the order on denotations are preserved. Only the completeness
    statement is exported from the lift's proof module; its local instances
    stay local.
    Native region inequalities follow
    ([`compiledRefinement_iff_orderedRegionValidity`](../../../Silmaril/SSA/Isotope/Bridge/RegionIter/Order/Complete/Thms.lean)).
    Take exactly typed native λSSA regions `r`, `r'` (full syntax, free type
    codes, same bound context and exit family) and a primitive theory `R` on
    LetIter terms closed under pure substitution. Then compiled refinement,
    the LetIter `Refinement` over `R` and `AbortSequence` between
    `encodeRegion r` and `encodeRegion r'`, holds exactly when
    `denoteRegion r ≤ denoteRegion r'` in every model of the same locally
    small ordered class in which `R` holds (`OrderedRegionValidity`). This
    composes the iff above with #7827. The syntactic side is refinement of the
    compiled programs, not an independent rewrite system on native regions.
    Regression ([`CompleteExample`](../../../Silmaril/SSA/Isotope/Bridge/RegionIter/Order/Complete/Example/Thms.lean)):
    `br 0 (inl ()) ≤ br 0 (flip ())` holds in every model of the class
    satisfying the coin theory. The compiled programs are not related in the
    other direction, because the Kleisli `SetM` coin model refutes it.
    Primitive theories need not be closed under substitution
    ([`refinement_substClosure_iff`](../../../Silmaril/SSA/Isotope/LetIter/Categorical/Ordered/Closure/Thms.lean)).
    Refinement over the pure substitution closure of `R` (with
    `AbortSequence`) is exactly ordered validity in the locally small class of
    models of `R` itself. A lawful ordered model of `R` satisfies every
    substitution instance by the categorical substitution lemma and monotone
    composition.
    Compiled LetCase refinement
    ([`LetCase.Ordered.compiled_iff`](../../../Silmaril/SSA/Isotope/LetCase/Ordered/Thms.lean)):
    native LetCase `Refinement` over a theory `R` and LetCase abort sequencing
    maps along `Morphism.CaseIter.embed` to LetIter refinement of the embedded
    programs (`compiled_of_refinement`). That compiled refinement is exactly
    ordered validity of the embedded derivations in the ordered strong Elgot
    class of models of the embedded theory. Hence native LetCase refinement is
    sound for that class (`valid_of_refinement`). The class is the Elgot
    subclass read through the inclusion, not all ordered distributive Freyd
    models. Note that main's native equational completeness
    `Finite.Stop.abortEquiv_iff_valid_general` also uses the Elgot class:
    `Reply.Valid` is `RepairedLocallySmallValidity` of the embedded
    derivations. For the empty theory, native completeness relative to that
    class follows from main's equational conservativity
    (`Stop.abortEquiv_iff_valid_empty`).
    Remaining gaps, in order:
    1. LetCase soundness in distributive Freyd models without `Iteration`:
       done for the direct LetCase denotation
       ([`denote_equiv`, `denote_abortEquiv`, `denote_le_of_refinement`](../../../Silmaril/SSA/Isotope/LetCase/Categorical/Equations/Thms.lean)).
       All 15 core laws are proved directly, including `letBeta` through the
       LetCase pure substitution lemma
       ([`denote_pure_bsubst`](../../../Silmaril/SSA/Isotope/LetCase/Categorical/Substitution/Thms.lean)).
       The model assumptions are typing coherence, shared tensor comparisons
       (central transported diagonals), a central unit and value
       interpretations of pure primitives. Refinement soundness holds for
       every hom preorder satisfying `FreydLaws` (monotone composition,
       whiskering and copairing). On the Elgot subclass the direct
       denotation agrees with the embedded one (`Embedded.denote_derivation`).
    2. Native completeness for all ordered distributive Freyd models, for
       nonempty substitution-closed theories. This needs a native separating
       syntactic model. First slice
       ([`LetCase.Syntactic`](../../../Silmaril/SSA/Isotope/LetCase/Syntactic/Thms.lean)):
       - the native LetCase syntactic category: one-variable LetCase terms
         modulo repaired `AbortEquiv`, built from LetCase syntax only;
       - a refinement preorder on its actual quotient homs;
       - monotone composition for substitution-closed theories (`comp_mono`);
       - reflection of one-variable representatives (`mk_eq_iff`,
         `mk_le_iff`);
       - a strict coin refinement in it
         ([`CoinExample`](../../../Silmaril/SSA/Isotope/LetCase/Syntactic/Example/Thms.lean)).
       Binary coproducts
       ([`LetCase.Syntactic` coproducts](../../../Silmaril/SSA/Isotope/LetCase/Syntactic/Coproducts/Thms.lean)):
       - injections `inl x` and `inr x`, and copairing `case x f g`;
       - laws from native `letBeta`, `caseBetaL`/`caseBetaR`, `caseEta` and
         `bindLetCase`;
       - `isColimit`;
       - monotone copairing, for both the native and Mathlib's chosen copairing
         (`descHom_mono`, `coprod_desc_mono`).
       Initial object
       ([`isInitial`](../../../Silmaril/SSA/Isotope/LetCase/Syntactic/Initial/Thms.lean)).
       Every one-variable term out of `empty` is exactly equivalent to `abort x`
       (`eq_abort`), by pure `letBeta` (with `abort x` pure) and
       `emptyInitial`. So `empty` is initial in the existing quotient, with no
       new rule, and the native category has finite coproducts.
       Whiskering
       ([`LetCase.Syntactic` whiskering](../../../Silmaril/SSA/Isotope/LetCase/Syntactic/Whisker/Thms.lean)):
       - left and right whiskering on the quotient homs, from `let₂`
         destructuring and `pair`;
       - left whiskering is a functor (`whiskerLeftHom_id`,
         `whiskerLeftHom_comp`, by native `letBeta`, `pairEta`, `pairBeta`,
         `bindLet`, `bindLetPair`);
       - right whiskering is a functor too (`whiskerRightHom_comp`, by the
         mirrored calculation, with no braiding);
       - both are monotone for substitution-closed theories (`whiskerLeft_mono`
         is the `FreydLaws` whiskering law).
       Unitors
       ([`leftUnitor`, `rightUnitor`](../../../Silmaril/SSA/Isotope/LetCase/Syntactic/Unitors/Thms.lean)):
       - isomorphisms on the quotient homs (`pair () x` and `let₂ x x₀`, and
         the mirror);
       - natural against whiskering by arbitrary arrows.
       Associator
       ([`associator`](../../../Silmaril/SSA/Isotope/LetCase/Syntactic/Associator/Thms.lean)):
       - an isomorphism `(X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)` from nested `let₂`
         destructuring and `pair`;
       - natural in each argument separately, for arbitrary arrows
         (`associator_naturality_left`, `_middle`, `_right`); no interchange
         of two arbitrary arrows is used;
       - `triangle` and `pentagon`.
       Every proof normalizes both sides to the same nested destructuring of the
       input, using pure `letBeta`, `pairBeta`, `pairEta`, `bindLet` and
       `bindLetPair`. No new syntax rule or iteration is involved.
       Premonoidal structure
       ([`premonoidalCategory`](../../../Silmaril/SSA/Isotope/LetCase/Syntactic/Premonoidal/Thms.lean)):
       - every pure one-variable term is central (`isCentral_of_pure`). Both
         schedules normalize past the paired destructuring, and the pure term
         is substituted by `letBeta`. Two arbitrary effects are never
         exchanged;
       - so the associator and both unitors are central;
       - a checked `PremonoidalCategory` instance on the repaired quotient,
         with the tensor of arrows defined as `f ▷ _ ≫ _ ◁ g`;
       - `freydLaws`: for a substitution-closed theory, the refinement preorder
         satisfies LetCase's `FreydLaws` (monotone composition, left
         whiskering and chosen copairing).
       Braiding
       ([`symmetricPremonoidalCategory`](../../../Silmaril/SSA/Isotope/LetCase/Syntactic/Braiding/Thms.lean)):
       - the pure swap `let₂ x (pair x₀ x₁)`, self-inverse;
       - natural in each argument separately for arbitrary arrows, with no
         interchange of two arbitrary arrows;
       - both hexagons and centrality;
       - a checked `SymmetricPremonoidalCategory` instance.
       Left distributor
       ([`distributivePremonoidalCategory`](../../../Silmaril/SSA/Isotope/LetCase/Syntactic/Distributor/Thms.lean)):
       - `nativeDistributor`: the copairing of the whiskered injections, with
         the pure inverse `let₂ x (case x₀ (inl (pair x₂ x₀)) (inr (pair x₂ x₀)))`
         by case and pairing;
       - Mathlib's canonical `DistributiveTensor.leftHom` on the chosen
         coproducts is the native distributor conjugated by the coproduct
         comparisons (`leftHom_eq`), so it is invertible;
       - checked `DistributiveTensor` and `DistributivePremonoidalCategory`
         instances.
       The interface has no nullary obligation (`X ⊗ 0 ≅ 0`). Its initial
       object is the native `empty`. Preservation of finite coproducts,
       including the initial object, is a field of `DistributiveFreydCategory`
       on the Freyd functor.
       Value category
       ([`Value`](../../../Silmaril/SSA/Isotope/LetCase/Syntactic/Values/Thms.lean),
       [coproducts](../../../Silmaril/SSA/Isotope/LetCase/Syntactic/ValueCoproducts/Thms.lean)):
       - the wide subcategory of classes with a pure representative, with no new
         quotient. Pure homs are central, but pure is not identified with
         central;
       - terminal `unit` (a pure unit-typed term is `()`);
       - binary products with the pure projections and pairing. Uniqueness is
         product eta for pure terms, from surjective pairing of variables
         (pure `letBeta`, `pairBeta`, `pairEta`, `bindLetPair`);
       - `CartesianMonoidalCategory` and `SymmetricCategory` on `Value`, with
         tensor objects and unit equal to the computation ones by `rfl`;
       - finite coproducts with pure injections, `case` copairing and `abort`.
         The inclusion preserves finite coproducts, including the initial
         object (`PreservesFiniteCoproducts`).
       Freyd functor
       ([`valueDistributiveFreydCategory`](../../../Silmaril/SSA/Isotope/LetCase/Syntactic/ValueFreyd/Thms.lean)):
       - on pure homs, native whiskering is the cartesian whiskering of
         `Value`. Keeping the whiskered component holds for any arrow;
         discarding it uses purity;
       - the native associator, unitors and braiding are the cartesian ones
         (checked against the projections; the unitors coincide
         syntactically);
       - `Functor.StrongSymmetricPremonoidal` with identity unit and tensor
         comparisons, since the objects are shared definitionally;
         `FreydCategory` (identity on objects) and `CentralUnit`;
       - `DistributiveTensor` on `Value`: the native value distributor is the
         computation one, with the pure inverse `distInvTm`;
       - a checked `DistributiveFreydCategory` instance on the inclusion.
       Type and instruction models
       ([`nativeTypeModel`, `nativeInstructionModel`](../../../Silmaril/SSA/Isotope/LetCase/Syntactic/NativeModel/Thms.lean)):
       - a type denotes its native object. The product and unit comparisons
         are identities, the coproduct comparison is the native/chosen
         comparison, and `empty` is initial;
       - a primitive denotes the class of `op f x`, which is pure when `f` is;
       - representative equations: `extend` and `bind` on classes
         (`extend_mk`, `bind_mk`); the `unit`, `op`, `inl`, `inr`, `abort` and
         `let₁` cases; bound variables denote their projection paths
         (`denote_bv`); free variables denote pure classes;
       - sequential pairing of classes is the class of `pair a b` for
         arbitrary `a`, `b` (`pair_mk`, `denote_pair`). The `let₂`
         environment repacking is the native associator, then the whiskered
         inverse associator (`map_envPairHom`, `denote_let₂`).
       - contextual `case`
         ([`caseWithContext_native`](../../../Silmaril/SSA/Isotope/LetCase/Syntactic/NativeCase/Thms.lean)):
         `caseWithContext J (s ≫ J ci) l r = bind J s (δ⁻¹ ≫ case x l r)`.
         Both sides evaluate the scrutinee once and pass the same kept
         environment to the selected branch. The inverse value distributor,
         after the coproduct comparisons, is the native inverse distributor
         (`denote_case`).
       Packing
       ([`denote_eq_pack_of`, `typingCoherent_of`](../../../Silmaril/SSA/Isotope/LetCase/Syntactic/Packing/Thms.lean)):
       - `pack Γ t` is `substAll` of the environment projection paths: bound
         index `i` by `boundVarTm i`, and a free name by `fst x` followed by
         its path through `Γ`. The empty context is `unit`, so every context
         is represented. `pack_hasType`;
       - `substAll` typing, pointwise congruence, and composition with
         renaming and bound substitution;
       - `denote d = [pack t]` steps for `fv`, `bv`, `op`, `unit`, `pair`,
         `inl`, `inr` and `abort`;
       - the assembled induction, and `TypingCoherent`, conditional on the
         three binder steps `Task.packLet₁`, `Task.packLet₂` and
         `Task.packCase`.
       Binder steps
       ([`packLet₁`](../../../Silmaril/SSA/Isotope/LetCase/Syntactic/PackingBinders/Thms.lean)):
       - at the explicit extension `pair (fst x) (pair (snd x) v)`, a free
         path is the old path at `x`, the newest bound path is `v`, and bound
         path `j + 1` is the old path `j` at `x` (`ext_free`, `ext_bound_zero`,
         `ext_bound_succ`);
       - the reassociated pair given to a `let₁` body is that extension
         (`repack_ext`), so `Task.packLet₁` holds (`packLet₁`);
       - after the native inverse distributor, each `case` branch is the `let₁`
         situation under the scrutinee binder (`case_repack`, `branch_pack`,
         `bindCase`), so `Task.packCase` holds (`packCase`);
       - the actual `envPairHom` repacking of a `let₂` body is the
         twice-iterated extension `ext (ext x (fst p)) (snd p)`
         (`let₂_repack`, `let₂Env_ext`); the target `let₂ (pack a) …` is
         matched by `bindPair` and surjective pairing on `p`, so
         `Task.packLet₂` holds (`packLet₂`).
       **`denote d = [pack t]` for every derivation (`denote_eq_pack`), and
       `TypingCoherent` for the native model (`typingCoherent`), hold
       unconditionally.**
       Reflection
       ([`native_refinement_iff`, `native_separating`](../../../Silmaril/SSA/Isotope/LetCase/Syntactic/NativeReflection/Thms.lean)),
       for closed syntax (names `Empty`, free context `nil`), any bound context
       (the empty one included) and any substitution-closed `R`:
       - the assembly term `pair () (pair (… pair () x_{n-1} …) x₀)` cancels
         every projection path (`boundVar_cancel`). Substituting it into
         `pack t` gives `t` back up to exact LetCase equivalence
         (`unpack_bsubst`);
       - packing preserves repaired refinement over `R`, so the model
         validates `R` (`pack_refinement`, `native_validates`), and the
         transport back holds (`refinement_of_pack`);
       - **`denote da ≤ denote db` iff `Refinement pe Γ₀ (theory R) β a b A`**,
         and `denote da = denote db` iff `AbortEquiv`;
       - `native_separating`: lawful ordered distributive Freyd
         (`FreydLaws`), typing-coherent, central unit, and satisfaction is
         exactly refinement.
       All-model soundness and completeness
       ([`refinement_iff_modelValid`, `closure_refinement_iff_modelValid`](../../../Silmaril/SSA/Isotope/LetCase/Syntactic/Completeness/Thms.lean)),
       for closed syntax:
       - `ModelValid pe R β a b A` quantifies over lawful ordered distributive
         Freyd models in `Type`. They are typing-coherent, have shared tensor
         comparisons, a central unit and pure primitives as value maps, and
         satisfy `R`. These are exactly the hypotheses of direct soundness,
         and the native model meets them;
       - for a substitution-closed `R`: `Refinement (theory R) ↔ ModelValid`;
       - for an **arbitrary** `R`:
         `Refinement (theory (SubstClosure R)) ↔ ModelValid R`, through the
         least typed pure-substitution closure (inclusion, minimality,
         closedness). A model satisfies the closure iff it satisfies `R`, by
         the direct substitution denotation lemma. Completeness is for the
         saturated relation. Refinement over `R` itself is contained in it, and
         they coincide when `R` is substitution-closed; in general the
         unsaturated relation is only shown sound;
       - a nonempty check: the single instance `op f x ≤ x` is not
         substitution-closed, but every lawful model satisfying it satisfies
         `op f t ≤ t` for every pure `t`.
       Environment substitution
       ([`equiv_substAll`, `refinement_substAll`](../../../Silmaril/SSA/Isotope/LetCase/Syntactic/EnvSubst/Thms.lean)):
       - `substAll` targets terms over any name universe. Two environment
         substitutions compose to one (`substAll_substAll`), and it commutes
         with bound substitution and instantiation;
       - a typed pure environment substitution (`PureEnvSubst`) preserves
         purity, every core axiom, exact equivalence and repaired
         equivalence, from any free context to any other
         (`equiv_substAll`, `abortEquiv_substAll`). It preserves directed
         refinement when each primitive instance maps to a target instance
         (`refinement_substAll`).
       Open reflection over the empty primitive theory
       ([`open_abortEquiv_iff`, `open_order_iff`](../../../Silmaril/SSA/Isotope/LetCase/Syntactic/OpenReflection/Thms.lean)),
       for any name universe and any bound context:
       - `NameResolved Γ`: every slot is named, and its name resolves in `Γ`
         to that slot's type. Anonymous slots and names shadowed at a
         different type fail it; shadowing at the same type passes (regression
         `OpenExample`);
       - the assembly `pair (ctxAssembleTm Γ) (boundAssembleTm n)` cancels every
         free and bound projection path. The bound case transports the closed
         cancellation along `equiv_substAll`. So `unpack (pack t) ≡ t` under
         every binder (`unpack_pack`);
       - packing preserves repaired equivalence over every context
         (`pack_abortEquiv`, `denote_eq_of_abortEquiv`); over a name-resolved
         context the transport back holds (`abortEquiv_of_pack`);
       - **`denote da = denote db` iff `AbortEquiv pe Γ β a b A`**, and for the
         empty primitive theory `denote da ≤ denote db` iff the same;
       - regression: `x : unit`, bound `y : unit`,
         `let z = x in (z, y)` against `(x, y)`, in both directions.
       Primitive theories over open syntax
       ([`open_refinement_iff`, `packed_refinement_iff`](../../../Silmaril/SSA/Isotope/LetCase/Syntactic/OpenTheory/Thms.lean)),
       over a name-resolved context:
       - pullback `OpenInstance pe R Γ`: an instance of the closed theory `R` is
         read in `Γ` only through a typed pure interpretation of its bound
         variables. Over closed syntax it is `R` itself
         (`openInstance_nil_iff`);
       - **for substitution-closed `R`, `denote da ≤ denote db` iff
         `Refinement pe Γ (openTheory pe R Γ) β a b A`**. Soundness needs no
         hypothesis on `Γ`;
       - pushforward `PackedInstance Γ R'`: an open theory is packed instance by
         instance and closed under substitution. Refinement over `R'` is
         contained in refinement over the pullback of that closure
         (`refinement_packed`), so the native model validates `R'`
         (`native_validates_open`). Completeness is for this saturation
         (`packed_refinement_iff`);
       - regression: the coin axiom under the binder `let z = x in _`, and the
         open instance `inl x ⊑ flip x`.
       Open syntax against all lawful models
       ([`open_refinement_iff_modelValid`, `open_closure_refinement_iff_modelValid`](../../../Silmaril/SSA/Isotope/LetCase/Syntactic/OpenCompleteness/Thms.lean)):
       - semantic environment substitution
         ([`denote_substAll_along`](../../../Silmaril/SSA/Isotope/LetCase/Categorical/EnvSubstitution/Thms.lean)):
         in any distributive Freyd model, substituting a whole environment
         from `Γ` to `Γ'` (any name universes) precomposes an environment
         map. Closed syntax read in `Γ` precomposes
         `lift (toUnit _) (boundTuple q)` (`denote_substAll_closed`);
       - `OpenInstance` now records the closed typing of the interpreted
         instance. It cannot be recovered after substitution (`abort e` has
         every type), and models only satisfy typed instances;
       - `OpenModelValid pe R Γ β a b A` is the closed `ModelValid` class with
         typing coherence at both `Empty` and `ν`, quantifying over models of
         the closed `R`;
       - soundness for any closed `R` and any `Γ`. For a substitution-closed
         `R` over a name-resolved `Γ`, `Refinement (openTheory R Γ) ↔
         OpenModelValid R`. For an arbitrary closed `R`, the same holds with
         `SubstClosure R` on the left and models of `R` itself on the right;
       - regression: the coin axiom under a binder, and the single closed
         instance `y ⊢ inl y ⊑ flip y` holding at the free name `x` in every
         model of it.
       Open primitive theories against all lawful models
       ([`packed_refinement_iff_modelValid`](../../../Silmaril/SSA/Isotope/LetCase/Syntactic/OpenTheoryCompleteness/Thms.lean)):
       - semantic packing comparison: in every lawful model each projection
         path of `pack Γ` denotes the read it encodes, through the model's
         iterated product comparisons. This covers the projections, their
         sequencing
         ([`denote_fst`, `denote_seq`](../../../Silmaril/SSA/Isotope/LetCase/Categorical/Projection/Thms.lean)),
         and the recursion of `ctxLookup` and `boundLookup`. So a model of the
         open theory `R'` satisfies its packed instances, with no hypothesis on
         `Γ`;
       - over a name-resolved `Γ`, the converse holds by unpacking, so the
         models of the packed instances are exactly the models of `R'`;
       - **`Refinement (openTheory (SubstClosure (PackedInstance Γ R')) Γ) ↔
         OpenTheoryModelValid R'`**, quantifying over models of `R'` itself.
         Completeness is for the saturated relation;
       - regression: the open instance `inl x ⊑ flip x` holds under a binder
         in every model of it.
       Still needed:
       - erasing slots the terms never read. The packing factors through the
         pure projection onto the resolved slots. This reflects equality only
         when that projection is split, that is when each erased slot's type
         has a closed pure inhabitant. An anonymous slot of type `empty` is
         expected to make every denotation over the context equal, so it must
         stay excluded. Unverified analysis, kept separate from the Elgot
         question;
       - conservativity over the Elgot subclass (3 below), as a separate
         statement;
       - the remaining model hypotheses for the intended class (shared
         comparisons, pure primitives, smallness).
    3. Conservativity of compiled refinement over LetCase refinement, which is
       native completeness relative to the Elgot subclass. This is a separate
       statement from 2: completeness for the direct distributive Freyd class
       does not by itself give completeness relative to the smaller Elgot
       subclass. Proved so far (all primitives effectful, `Ty α`, purity
       `false`, closed syntax, any bound context):
       - the empty theory (#7938, from `Finite.Stop`'s equational separator);
       - primitive-identification theories
         ([`Identify.refinement_iff_valid`](../../../Silmaril/SSA/Isotope/LetCase/Ordered/Identify/Thms.lean)).
         These are nonempty and substitution-closed. An idempotent,
         type-preserving renaming of primitives collapses every closure
         instance to a diagonal pair, which reduces them to the empty theory.
         Refinement is repaired equality of the collapses.
       Directed theories, first slice
       ([`Directed.not_valid_reverse`](../../../Silmaril/SSA/Isotope/LetCase/Ordered/Directed/Thms.lean)):
       - the Kleisli category of nondeterministic tagged traces, ordered by
         inclusion of outcomes, satisfies the ordered `Laws`, iteration
         included
         ([`TraceModel.traceLaws`](../../../Silmaril/SSA/Isotope/LetIter/Categorical/Ordered/TraceModel/Thms.lean));
       - for one inequality `op lo t ⊑ op hi t` between two primitives of the
         same type, added to any signature, #6781's pending-request trace
         model with `hi` also answering as `lo` satisfies the theory. It
         distinguishes the reverse, so the reverse is neither valid in the
         ordered Elgot class nor natively derivable;
       - **ordered readback and conservativity at every bound context**
         ([`refinement_iff_valid`, `refinement_iff_drun`](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/Directed/Thms.lean)).
         At an atomic context, inclusion of directed runs at the canonical
         environment reflects into native refinement over `lo ⊑ hi`:
         - pending tags at the empty log identify heads, and a left `lo` may
           match a right `hi` at the same operand;
         - the left head's own exchange cancels continuations, including
           through `hi`'s `lo` alternative;
         - empty replies have no shape;
         - shape extensionality for refinement closes each slot.
         Any other context reduces to an atomic one, as in #6781. A non-atom
         slot is exchanged to the newest position, which is a typed renaming
         stable for the theory, so runs keep their exact labels. It is then
         split by its shapes (empty, unit, sum, product, atom).
         Refinement over this theory is exactly validity in the ordered
         strong Elgot class. Regressions:
         - two requests with a branch;
         - a product slot `unit × (unit + unit)` supplying the operand and the
           branch.
         In both, the forward direction is valid and derivable, and the
         reverse is neither.
       A preorder on primitives
       ([`refinement_iff_valid_pre`](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/Preorder/Thms.lean)):
       - the setting is a signature `PSig K P src trg` whose fibre `P k` of
         primitives `src k → trg k` carries any `Preorder`. Equivalences and
         cycles are allowed. The axioms are `op ⟨k, p⟩ t ⊑ op ⟨k, q⟩ t` for
         `p ≤ q`;
       - a primitive answers with the own-labelled traces of every primitive
         below it. The axioms hold by inclusion of downsets;
       - readback at request heads:
         - the left head's own pending tag gives `p ≤ q` and equal operands;
         - its own labelled exchange recovers the right continuation at the
           same reply, whichever lower alternative of the right head supplied
           it;
         - contexts are reduced to atomic ones as for `lo ⊑ hi`;
       - refinement over the preorder theory is exactly run inclusion and
         exactly ordered strong Elgot validity, at every bound context.
         Moreover `op p x ⊑ op q x` iff `p ≤ q` at an inhabited operand type;
       - regression: the chain `a ≤ b ≤ c` composes to `a ⊑ c` and the
         reverse fails; `d` is incomparable both ways; the cycle `e ≤ f ≤ e`
         has `e ≠ f`; a two-request program refines one way only.
       Free names
       ([`open_refinement_iff_elgot`](../../../Silmaril/SSA/Isotope/LetCase/Syntactic/OpenPreorder/Thms.lean)):
       - the model class is exactly the closed one. In a strong Elgot model
         the embedded LetIter denotation is the direct LetCase one, and the
         LetIter order laws give the LetCase ones;
       - closed typing coherence gives coherence at every free context, since
         the #8130 packing comparison is a split epimorphism;
       - models of the closed preorder axioms satisfy the direct open axioms;
       - open inequalities pack to closed ones. #8164's closed
         conservativity and #8114's unpacking then give completeness;
       - over a name-resolved free context, open refinement over the direct
         axioms `op ⟨k, p⟩ t ⊑ op ⟨k, q⟩ t` is exactly open ordered strong
         Elgot validity. Soundness holds at every free context. The pullback
         of the closed axioms and the direct open axioms generate the same
         refinement (`pullback_iff_direct`);
       - regression: free `x`, a binder and the chain `a ≤ b ≤ c`; the
         reverse fails after closing at `x = ()`.
       Still open:
       - directed theories with non-primitive sides, comparisons across
         primitive types, or mixed purity;
       - free contexts with anonymous or ill-resolved slots, for completeness;
       - an iteration completion of the native ordered syntactic model, as
         an alternative route.
    4. LetSeq, through `Morphism.SeqCase.embed_refinement`, once 1 to 3
       hold for LetCase.
    5. Acyclic native SSA regions over LetCase, through the acyclic encoders,
       as #7929 does for LetIter. Done for outward single-exit endpoints over
       the test signature `TSig` (pure generators, the test, visible requests,
       `abort` through empty replies) at `TEff.pure`
       ([`Bridge.Acyclic.Native.Ordered`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Native/Ordered/Thms.lean)):
       the existing native `OrderedRegionValidity` at the endpoint typings is
       exactly LetCase refinement of the compiled code
       (`Endpoint.orderedRegionValidity_iff_refine`), exactly ordered validity
       of the compiled derivations, exactly inclusion of the compiled runs in
       every test model, and exactly refinement of the computed keyed normal
       forms at every canonical context leaf. Soundness
       (`orderedRegionValidity_of_code`) holds at any signature over `Ty α`.
       Native syntactic ordered replay
       ([`Native.Ordered.Replay`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Native/Ordered/Replay/Thms.lean)):
       `CodeLe` on written single-exit code is the typed contextual and
       transitive closure of native `ReplayEqv` on the guarded embeddings,
       the oriented request-label step on operands (`OpLe`), and congruence
       at every structured position. `CodeLe.sound` gives native ordered
       validity. Native pure β
       ([`Native.PureReplay`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Native/PureReplay/Thms.lean)):
       `ReplaySeed`'s let β is value β, and its existing pure discharge needs
       constructor values at every input (atom-free) and no pure
       instructions, so it does not apply to `TSig`. `PureReplayEqv` adds the
       narrowly typed native seed `PureBeta.Step` (`let x = a in r ⟶ r[a/x]`
       for a typed pure operand, any region body), sound at every coherent
       model whose pure instructions are value maps (by `Tm.Pure.denotes_map`
       and `RegionDenotes.substValue`, no compiled premise). It discharges
       the reified pure let-β frame for every signature (`pure_let_beta`), so
       every LetCase equation replays natively (`reify_equiv_pure`). With
       `CodeLe` over `PureReplayEqv`, the label law, equations, and the `op`,
       `inl`, `inr`, `let`, `case` (scrutinee and branches) and `let₂`
       (scrutinee and body) congruences replay unconditionally. On the
       regression's written CFG, `CodeLe` holds exactly for ordered labels.
       Independent native derivations
       ([`PureReplay.Example`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Native/PureReplay/Example/Thms.lean)):
       sharing `g(a)` across a request continuation is one pure β step;
       pruning a repeated `test(g(a))` across a request is pure β, case
       extensionality (`caseValue`), `caseInl`/`caseInr`, `letValue` and pure
       β, giving native ordered validity both ways. Typed renaming is
       admissible (`CodeLe.rename`, through `Code.rename` and
       [`Code.guardedSSA_rename`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Rename/Thms.lean)),
       so both `pair` components replay by the native left-to-right A-normal
       form. Native empty sequencing (`PureReplayEqv.abort_seq`, the existing
       sound seed `ReturnStep.splitAbort`) gives the `abort` congruence. So
       every compiled refinement replays natively
       (`CodeLe.of_refinement`): on reified renderings `CodeLe` is exactly
       LetCase refinement and native ordered validity
       (`CodeLe.ofLetCase_iff`, `CodeLe.ofLetCase_iff_valid`). Regressions:
       [`Ordered.PairExample`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Native/Ordered/PairExample/Thms.lean)
       (strict request refinement in a pair's second component under a
       request first component) and
       [`Ordered.AbortExample`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Native/Ordered/AbortExample/Thms.lean)
       (a request with an empty reply followed by unreachable code, natively
       equal to a direct `abort`; moving an observable request before the
       `abort` is not derivable). The written-code round trip is native
       ([`Code.roundTrip_in`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Native/Comparison/Thms.lean),
       in every contextual extension of the replay seed, at every signature).
       It is a structural induction on the written guarded embedding
       ([`Code.roundTrip_of_operand`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Syntactic/Thms.lean)):
       written `let` becomes a join by the linked join law, `let₂`, `case`
       and `join` are congruences, and each branch operand uses the replay
       seed's operand reifier. So at the outward single-exit `TSig` endpoints
       at `TEff.pure`, `CodeLe` on **written** code is exactly compiled
       refinement and exactly native ordered validity (`CodeLe.iff_refine`,
       `CodeLe.iff_valid`). Regression
       ([`Ordered.WrittenExample`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Native/Ordered/WrittenExample/Thms.lean)):
       a CFG written with region lets and a compound returned operand,
       whose guarded embedding differs from its rendering, is compared
       natively with itself and with the join-written `codeT` exactly for
       ordered labels; testing `g(a)` instead of `g(y)` is rejected.
       Finite outward multi-exit endpoints
       ([`Native.Ordered.MultiExit`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Native/Ordered/MultiExit/Thms.lean)).
       For written `FiniteExit` code at an ordered exit list `List.ofFn E`,
       `ExitLe` is native ordered replay on the **actual regions**. It is
       generated by native equational replay at the exit list and by
       single-exit `CodeLe` under the native decoder CFG (`unpackLink`:
       `linkExits` to `unpackExits`). Exits are packed into the existing
       right-nested sum in exit order, so equal payload types stay
       distinct. The native pack/unpack round trip
       (`FiniteExit.unpack_roundTrip`), model-wise order reflection through
       the label packing isomorphism (`FiniteExit.valid_iff_encode`) and
       `CodeLe.iff_valid` give `FiniteExit.exitLe_iff_valid`: `ExitLe`
       between the actual regions is exactly native ordered validity of the
       multi-exit endpoints. Regression
       ([`Ordered.MultiExitExample`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Native/Ordered/MultiExitExample/Thms.lean)):
       two exits of payload type `()`; a strict request label on the live
       exit holds one way only, and swapping the two exits is rejected.
       Scope: acyclic single-entry code with outward exits only, `TSig`,
       `TEff.pure`. Payload types may repeat or be `empty`; any bound
       context. Not claimed: cyclic or non-outward interfaces, other
       signatures and purity tests.
       In the refinement institutions
       ([`Native.Ordered.Institution`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Native/Ordered/Institution/Thms.lean)):
       written finite-exit inequalities form an institution
       `orderedExitInstitution` over the existing signature category
       `InstrSig τ ε` and the existing ordered region models. Sentences are
       relabelled at the same exit list (`relabelExit`), and models use the
       existing reduct. There are comorphisms over the identity to the native
       region refinement institution:
       - `exitNativeComorphism`: the actual multi-exit regions;
       - `exitPackComorphism`: the packed single-exit code at the nested exit
         sum. Its satisfaction law `packLe_iff` is exact in every ordered
         model, for the model's own order;
       - `exitCompileComorphism`: the composite with the existing compiler
         comorphism to compiled LetIter.

       At `TSig`/`TEff.pure`:
       - request-label reindexings are signature maps (`labelHom`), fixing
         generators and the test;
       - order-preserving reindexings carry `ExitLe` (`exitLe_relabel`);
       - `ExitLe` holds in every admissible model (`regionLe_of_exitLe`);
       - `ExitLe` is exactly entailment of the packed LetCase sentence in the
         LetCase refinement institution (`exitLe_iff_entails`).

       Regression
       ([`Ordered.InstitutionExample`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Native/Ordered/InstitutionExample/Thms.lean)):
       two equal-payload exits and the nonidentity reindexing `raise`.

       Model-level LetCase bridge
       ([`Native.Ordered.LetCaseModels`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Native/Ordered/LetCaseModels/Thms.lean)).
       A comorphism into the unrestricted LetCase ordered-algebra
       institution with the packed sentence map is obstructed
       (`no_packed_corridor_into_letCase`, at `J` with shared tensor
       comparisons): the discrete syntax algebra separates the two distinct
       packed terms of a join sentence that holds in every ordered model.
       The correctly oriented bridge:
       - each posetal ordered region model goes to its LetCase ordered
         algebra of typed arrows (`PosetalModel.arrowAlgebra`; operations are
         monotone by `Ordered.Laws`);
       - satisfaction is exact model-wise for written finite-exit sentences
         and for reified LetCase sentences (`exit_holds_iff`,
         `reified_holds_iff`);
       - naturality is an equality under every signature map, including label
         reindexings (`arrowAlgebra_reduct`);
       - the realized institution has a forgetful comparison comorphism from
         the existing LetCase refinement institution (`forgetComorphism`),
         and a corridor from written exits (`exitRealizedCorridor`);
       - `ExitLe` holds in every admissible arrow algebra
         (`exitLe_holds_arrow`);
       - the syntactic square `packedPair (mapExit g e) = Pair.map
         (casePres.map g) (packedPair e)` holds, derivations included
         ([`PackedNaturality`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Native/Ordered/PackedNaturality/Thms.lean),
         from application/cast agreement `translate_eq_relabelOperand`,
         pack-encode naturality and compilation naturality). With it, the
         written-exit corridors form a bundled comorphism into the realized
         institution (`exitRealizedComorphism`);
       - for **all** ordered region models
         ([`Reflection`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Native/Ordered/Reflection/Thms.lean)),
         each carrier of the arrow algebra is reflected to its posetal
         quotient (mutually `≤` arrows identified; operations descended
         through representatives). The quotient map preserves and reflects
         `≤` and commutes with evaluation and signature reducts. Satisfaction
         of written exit sentences is exact (`exit_holds_reflected`). The
         bundled comorphism into the reflected institution is
         `exitReflectedComorphism`, with a forgetful comparison from LetCase
         refinement and a restriction to posetal models that recovers the
         posetal corridor (`exitReflected_realized`).

       - reflection at one fixed `J`
         ([`FixedJ`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Native/Ordered/FixedJ/Thms.lean)).
         An arbitrary fixed `J` does not reflect: the Kleisli functor of the
         terminal monad (`JCollapse`) has singleton hom-sets, so every
         inequality is valid there (`fixedRegionValidity_collapse`). It still
         admits models of the class on the canonical code objects
         (`collapse_admits`). A sufficient criterion is test reflection
         (`TestReflectingAt`): with the type model and hom preorder fixed, each
         test assignment has an instruction model of the class whose compiled
         LetCase order includes its runs; then fixed validity gives `ExitLe`
         (`TestReflectingAt.exitLe`). The canonical test models share `JT`,
         the code objects `MT`, the tensor comparisons and `traceHomPreorder`,
         and only the test assignment varies (`testReflectingAt_trace`). So
         `ExitLe` is exactly validity at that one fixed `J`, `M` and order
         (`FiniteExit.exitLe_iff_traceValid`). In reflected-model form,
         `ExitLe` holds exactly when every admissible model over `JT`
         satisfies the packed sentence (`exitLe_iff_reflected_trace`).
         Regression
         ([`FixedJExample`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Native/Ordered/FixedJExample/Thms.lean)):
         both the swap of two equal-payload exits and a strict request key
         are valid at `JCollapse`, but neither is `ExitLe`, and `JT`
         refutes both. The criterion is sufficient, not necessary.
       - transport to checked acyclic flat tables at their original exits
         ([`Flat`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Native/Ordered/Flat/Thms.lean)).
         The tables are the captured positional CFGs `Positional.Capture.Table`
         under the global rank check. Their rows read the ambient context and
         their packet, and jump or case to rows or to outward exits.
         - Model-wise: in every coherent ordered model, the original flat
           arrows are ordered exactly when the structured `FiniteExit` arrows
           are (they are equal). Equally, exactly when the packed LetCase
           arrows are, through the explicit context comparison and the exit
           map `labelInject 0 ≫ unpackLabelExit` (`Table.denote_le_iff_letCase`).
         - Natively: `ExitLe` between the original flat regions is `ExitLe`
           between their realizations, by the existing native flat replay
           `Table.toFiniteExit_replay` (once-bound CFG η and local branch β).
         - `Table.exitLe_iff_valid` is completeness at the original flat
           interface. `Table.exitLe_iff_refine` gives translated LetCase
           refinement, not a native flat rewrite, and
           `Table.exitLe_iff_traceValid` gives validity at the fixed `JT`.
         Regression
         ([`FlatExample`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Native/Ordered/FlatExample/Thms.lean)):
         a four-row table with a reachable join and two `()` exits. The label
         step is a native flat derivation (`flat_native`), `lo < hi` holds one
         way only (`flat_strict`), and swapping the join row's exits is
         rejected (`flat_swap_not`), via equal test-model runs with the
         structured two-exit code.
       - the reachable-only checker on `FiniteCFG` rows with `let` and `let₂` bodies
         ([`FlatLetCase.Exit`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/FlatLetCase/Exit/Thms.lean),
         [`FlatReach`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Native/Ordered/FlatReach/Thms.lean)).
         - `FiniteExit` has a pair-destructuring case `let₂`. It evaluates its
           pair operand once and binds the first then the second component.
           Typing, encoding, the denotation square, the packed reification,
           signature maps and relabelling all extend to it.
         - `exitReachable` writes the reachable expansion as `FiniteExit` at
           the original exits, compiling each row under a renaming.
         - `exitReachable_replay`: `g.erase` is natively equal to it. The
           proof applies `reentry` at each entered row and local branch β at
           each local jump, and discards the whole CFG at each exit
           (`cfgBrExit`/`cfgZero`/`cfgOutward`). Unreachable rows are only
           typed, so they may be cyclic or destructure pairs.
         - `exitReachable_term`: its packed term is exactly the term emitted
           by `compileReachable`.
         - `compileReachable_unpack`: with the #8569 pack/unpack round trip
           and `Code.roundTrip_in`, `g.erase` is natively (`PureReplayEqv`)
           `unpackLink (List.ofFn D) ((compileReachable w r).guardedSSA 0)`.
           No erased-tree agreement is used.
         - At `TSig`: `exitLe_iff_valid`, `exitLe_iff_refine` (translated
           LetCase refinement) and `exitLe_iff_traceValid`, with no condition
           on any row.
         Regressions:
         - [`FlatReachExample`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Native/Ordered/FlatReachExample/Thms.lean):
           a reachable join, a `let` row, an unreachable two-row cycle and two
           `()` exits. `lo < hi` holds one way only, and the exit swap is
           rejected.
         - [`FlatPairExample`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Native/Ordered/FlatPairExample/Thms.lean):
           the entry destructures the effectful pair reply `r_l(a) : () × ()`
           once, tests the first component, and jumps to a join row with the
           selected component. The label law holds exactly (`flat_label_iff`),
           and swapping the used components is rejected (`flat_swap_not`).
         Both tables pass `entryCheck` and fail the global rank check.
       - one reachable loop header
         ([`Loop`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Native/Ordered/Loop/Thms.lean)).
         `loopRegion a body` is `cfg (br 0 a) 1 [body]`. The body is typed at
         `A :: L`, with the back edge at position `0`.
         - Model-wise square `loopRegion_denote`: the native loop arrow is the
           strong Elgot `contextualLoop` of the body arrow, behind the
           dispatcher isomorphisms. This is `RegionDenotes.cfg` with the
           one-label collective made explicit.
         - `loopRegion_mono`: the loop arrow is monotone in the body arrow.
           The cycle uses iteration monotonicity `Laws.iterate_mono` (via
           `contextualLoop_mono`).
         - `LoopLe` closes native ordered replay `ExitLe` under the loop
           congruence. `LoopLe.sound` gives native ordered validity of the
           actual cyclic regions.
         - `FiniteExit.loop_valid_of_exitLe` lifts acyclic body refinement to
           loops with the same entry operand.
         - The converse is not claimed: whole-loop observations can agree
           while bodies differ.
         Regression
         ([`LoopExample`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Native/Ordered/LoopExample/Thms.lean)):
         a loop whose back edge carries the request `s_l(x)`, with one exit.
         `l ≤ l'` lifts natively (`loop_native`, `loop_valid`). At the body
         level `lo < hi` is strict and the back-edge/exit swap is rejected.
         Whole-loop rejection is open: it needs an adequacy lemma for
         `contextualLoop` in the `CObs` trace model.
       Operational reflection of flat RTL tables is separate work.
    Consequently ([`Table.nativeAgree_iff_iterAbortEquiv`](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Iter/Validity/Thms.lean))
    two cyclic tables agree natively in every repaired-class model exactly
    when their compiled loops are LetIter abort-equivalent (an equational
    characterization with uniformity, not a decision procedure). With finite
    unfolding certificates this reduces to LetCase `AbortEquiv`
    (`Table.nativeAgree_iff_abortEquiv`, via `unfold_validAt_iff`); since
    positional blocks branch only on primitive results, such certificates
    exist essentially when the entry reaches no cycle. Open: adequacy of
    `NativeAgree` for the operational runs of cyclic tables.
    Loops certified by finite unfolding (`ANF.Unfold`): two LetIter
    programs, each related by a native LetIter equation (finitely many
    `fixpoint` unfoldings with the residual loop in a dead branch) to the
    embedding of a finite LetCase term, are valid in the repaired class
    exactly when those terms are `AbortEquiv` (`unfold_validAt_iff`).
    `LoopExample`: a loop iterating twice and one iterating once are valid,
    and loops exiting with swapped requests are not. Not covered: loops
    without such a certificate.
    `TypedExample` applies this to the `ANF.Shaped` programs written as
    ΛSSA (`retest` binds its request by a one-block CFG). The comparator
    needs only inhabited pure results (`PureInhabited`, implied by
    `PureSum`): its pins are realized from one total choice (`inhChoice`),
    so `EExpr.typed_iff`, the DispTree comparator and the ΛSSA bridge accept
    results with avoidable `empty`. `ANF.Inhabited` uses
    `g : atom → (atom × empty) + atom`: its dead `inl` branch equals `abort`
    of the payload, and its `inr` payload is observed. Not covered: loops.
    `ShapeTree.Pin.Example` is a fixed regression: under
    `pick(x) = inl (a, b)` and after `r ← get(x)`, re-testing `pick(x)` is
    natively `keep(b)`; re-testing `pick(r)`, on a reply that may alias `x`,
    is a different key and separates. Testing `pick(x)` again makes its
    `inr` side dead; pinning it again to `inr` is a collision that no choice
    realizes, while a fresh pin of `pick(r)` is realizable.
  - Compound input slots (`ShapeTree.Open`): `OpenPair` is a witness for
    comparing two source terms whose context has compound slots: at chosen
    non-atom slots, both terms are exchanged (`exchangeFun`, now in the
    header `Stop.Exchange`) and opened at every shape, until both are
    `ShapeSrc` witnesses. `pair_iff` is completeness for such pairs. Runs,
    not validity, are transported: validity gives equal runs in every
    admissible choice model, and runs of openings at separated environments
    are runs of the originals read back through the shape and the exchange
    (`mrun_open_pull`); compound slots hold shape values and get no codes of
    their own. In `ShapeTree.Open.Example`, an earlier `p : atom × atom` is
    destructured with a later `y` present, `b` keys `look` and `a` is kept;
    keeping `b` instead separates. A slot of type `empty` is opened with no
    shapes.
  - Still blocking full loop-free LetCase:
    - derivation-directed compilation covers ordinary typed terms with
      requests in sequenced positions, but not effects inside constructor
      arguments (no core sequencing law) or non-atomic roots; the general
      `DispSrc` still needs per-shape witnesses;
    - `ShapeSrc` subterms (atom-summand tests without shape openings) are
      not embedded in `DispSrc`;
    - the older `ControlTree`/`Frag`/`Comp` fragment is not yet ported to
      shape trees (`ShapeComp` covers computations with symbolic returns);
    - non-symbol keys or arguments: nested calls;
    - `abort` on terms of type `empty` other than computations (`ShapeComp`)
      or in live contexts;
    - compound input slots opened differently by the two terms (`OpenPair`
      opens the same slots for both);
    - loops.
  [Fragment](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/Frag/Thms.lean) ·
  [Payload-dependent key](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/Frag/Example/Thms.lean) ·
  [Let-bound case](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/Frag/Bind/Thms.lean) ·
  [Product reply](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/Frag/Pair/Thms.lean) ·
  [Sum reply](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/Frag/Sum/Thms.lean) ·
  [Any reply shape](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/ShapeReply/Thms.lean) ·
  [Nested reply](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/ShapeReply/Example/Thms.lean) ·
  [Shape dispatch](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/ShapeClosure/Thms.lean) ·
  [Shape under a prefix](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/MixedPrefix/Thms.lean) ·
  [Pinned re-test after a shape request](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/MixedPrefix/Example/Thms.lean) ·
  [Shape trees](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/ShapeTree/Thms.lean) ·
  [Nested shape requests](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/ShapeTree/Example/Thms.lean) ·
  [Let-bound shape computation](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/ShapeTree/Bind/Thms.lean) ·
  [Aborts on empty replies](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/ShapeTree/Abort/Thms.lean) ·
  [Bound Boolean pure result](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/ShapeTree/PureBind/Thms.lean) ·
  [Compound input slots](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/ShapeTree/Open/Thms.lean) ·
  [Earlier compound input](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/ShapeTree/Open/Example/Thms.lean) ·
  [Pinned compound payload](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/ShapeTree/Pin/Example/Thms.lean) ·
  [Dispatched tests](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/ShapeTree/Disp/Thms.lean) ·
  [Dispatched pair re-test](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/ShapeTree/Disp/Example/Thms.lean) ·
  [Compound pure sources](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/ShapeTree/Disp/Src/Thms.lean) ·
  [Nested sum-of-product source](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/ShapeTree/Disp/Src/Example/Thms.lean) ·
  [Pure outputs as request arguments](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/ShapeTree/Disp/FreeArg/Thms.lean) ·
  [Dispatch keys on pure outputs](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/ShapeTree/Disp/FreeKey/Thms.lean) ·
  [Destructured pure product](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/ShapeTree/Disp/PureLet2/Thms.lean) ·
  [Nested sum-valued pure calls](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/ShapeTree/Disp/SumArg/Thms.lean) ·
  [Derivation-directed ANF](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/ShapeTree/Disp/ANF/Thms.lean) ·
  [ANF over nested pure arguments](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/ShapeTree/Disp/ANF/Example/Thms.lean) ·
  [Requests in argument positions](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/PureAtom/ShapeTree/Disp/ANF/Effect/Thms.lean)
- Named free contexts, over any name type, are handled through closing; every
  primitive is still effectful. `Stop.Named.NamedValid` is the existing named
  LetIter validity `RepairedNamedLocallySmallValidity` of the embedded
  derivations. Its models are typing coherent for the name type and see every
  slot of the free context, including anonymous and shadowed slots.
  - `Stop.Named.closeTm` moves the free slots behind the bound context, as the
    LetIter closing does. It commutes with the inclusion into LetIter
    (`embed_closeTm`) and preserves exact typing.
  - `Stop.Named.Ambient` compares closings by the existing repaired LetCase
    relation at the full closed context. `namedValid_iff_ambient` proves
    named validity equals this ambient relation, at every name type, free
    context, bound context and signature over `Ty α`. The proof uses that the
    named and closed model classes coincide, then repaired LetIter
    completeness and `Stop.abortEquiv_iff_valid_general`. `ambientSetoid` is
    the corresponding quotient on exactly typed terms.
  - Native repaired equations at the named context are sound
    (`namedValid_of_abortEquiv`) and migrate into the ambient relation. They
    are strictly finer when a slot is hidden. In
    `Named.Example.hiddenCtx` the name `()` reaches an atom and the newest slot
    is anonymous and empty. `inl ()` and `inr ()` are valid there
    (`hidden_empty_valid`) but not natively related
    (`hidden_empty_not_abortEquiv`). Native completeness at contexts where
    every slot is visible would need a LetCase reopening of closed equations,
    which is not proved here.
  [Named reflection](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/Named/Thms.lean) ·
  [Hidden empty slot](../../../Silmaril/SSA/Isotope/LetCase/Structural/Finite/Stop/Named/Example/Thms.lean)
- At a fixed finite structural primitive signature and structural older
  context, the native LetCase equation classes at literal packed inputs
  form a category. The typed input variable is the identity and the typed
  let is composition. The let weakens its receiver below the bound
  intermediate result, so every hom keeps the same older captures. The
  actual ranked emitter and the checked readback are functors between the
  written linking category and this native category. They compose to the
  identity functor in both orders, which gives an equivalence of
  categories with identity unit and counit. Objects are nonempty ordered
  interfaces, and the native laws are transported along the emission and
  readback squares. The regression composes independently written terms
  and graphs under two older captures, takes both round trips, and
  separates two terms that differ only in the capture they read.
  [Written category and hom squares](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/Thms.lean) ·
  [Native category and equivalence](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Thms.lean) ·
  [Captured composition and round trips](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Regression.lean)
- A semantic functor takes the native captured LetCase category to the
  handled-trace program category at one primitive tree interpretation and
  one reply policy. Handled-trace programs have a single input, so every
  older capture is carried beside the input in a product and returned
  beside the result. With no older captures the packed program is the
  operand itself. Composing with the actual ranked emitter gives the
  functor on written graphs, and both triangles over the emitter and the
  checked readback commute. The source equality is the native equation
  relation and the target equality is mutual handled-trace inclusion at
  the fixed policy. The identity and composition equations are equalities
  of interaction trees in every older environment, including for the
  emitted written link. The functor is not faithful at one policy: the
  regression has two different native classes that a state-flipping
  policy sends to the same arrow. That regression packs an independently
  written term with one older capture and two unit-payload exits, and
  checks the pending request, the exit chosen by the handler state, and
  the second request of a composite.
  [Packing](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Defs.lean) ·
  [Functors and contextual equations](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Thms.lean) ·
  [State-dependent handler](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Regression.lean)
- At the free request and reply interpretation, handled traces reflect
  native equality of captured operands over a structural older context.
  Each primitive is one request with its typed argument, answered at its
  declared result type. The outcomes of the ordered trace semantics are
  the complete finite histories of the free tree. Two operands that are
  not natively equal therefore have a complete history, at some packed
  input, that one shows and the other does not. A reply policy that can
  replay every complete history from some state gives a faithful semantic
  functor, on native classes and on written graphs. The permissive policy
  and the policy scripted by an expected history are of this kind. The
  premise cannot be dropped: the state-flipping policy never repeats a reply,
  cannot replay the history in which a reply repeats, and identifies two
  different native classes that the scripted and permissive policies
  separate. The result is for this free interpretation, for the finite
  structural signature, and for acyclic captured terms.
  [Free interpretation and policies](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Reflection/Defs.lean) ·
  [Reflection and faithfulness](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Reflection/Thms.lean) ·
  [Separating history](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Reflection/Regression.lean)
- The directed version compares three relations on captured operands at
  the free interpretation. The tree relation includes every finite
  observation of one free tree in the other, in every older environment,
  with pending requests. The outcome relation includes the ordered
  complete outcomes of the ordered trace semantics. The third is
  handled-trace inclusion of the packed programs at a reply policy. Replay
  reads only the completed exchanges of an observation, so a policy that
  replays every complete history replays every finite observation. At
  such a policy, handled-trace inclusion is the tree relation, and the
  comparison commutes with the ranked emitter and the checked readback.
  Acyclic terms never diverge silently, and a tree without divergence is
  maximal for inclusion of observations. All three relations are therefore
  native equality on this fragment, and the hom order on the image of the
  semantic functor is discrete. The outcome relation needs the inhabited
  reply types of the signature. A tree-level example with an empty reply
  type has no complete observation and loses its pending request, and
  silent divergence is strictly below a request.
  [Directed relations](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Refinement/Defs.lean) ·
  [Bridge and collapse](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Refinement/Thms.lean) ·
  [Pending request and limits](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Refinement/Regression.lean)
- The captured comparison is connected to the existing institutions. The
  sentences are the existing ranked, grammar and LetCase equations at the
  finite structural signature, each read as a directed sentence. The
  models are the existing handled-trace models over the free requests. A
  directed sentence holds when the existing trace-refinement sentence
  between the two free trees holds in every environment. The existing
  emission and readback of sentences are corridors with the identity on
  models, and they give exactly the endpoints of the written and native
  captured categories. On those endpoints, satisfaction is the hom order
  under the semantic functors. A model that replays every complete
  history from an initial state satisfies a directed captured sentence
  exactly when its sides are natively equal, over a structural older
  context. The model that admits every reply is of this kind, so validity
  in all handled models is native equality. The state-flipping model
  satisfies a sentence between two different native classes. An injective
  renaming of primitives that keeps each argument and reply shape is a
  morphism of the handled-trace signatures. The free tree of a renamed
  operand is the request translation of the original tree, so a renamed
  sentence holds in a model exactly when the original holds in the
  reduct. The renamed sentence keeps its typing index. It is the sentence
  map of the existing LetCase institution at the relabelling, and the
  existing type-changing sentence map at the relabelling. Grammar and
  ranked sentences are renamed by their existing signature maps. Every
  relabelling between finite structural signatures is such a renaming, so
  LetCase, grammar and ranked sentences form institutions over the
  category of structural signatures and injective relabellings. Emission
  of ranked sentences and rendering of grammar sentences are natural in
  the renaming, and readback is natural up to satisfaction. Signature
  morphisms that translate types are not morphisms of this category.
  [Sentences, models and rooms](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Defs.lean) ·
  [Satisfaction squares](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Thms.lean) ·
  [Renamings](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Renaming/Thms.lean) ·
  [Institutions over renamings](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Renaming/Category/Thms.lean) ·
  [Three models and a renaming](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Regression.lean)
- The handled-trace reading is compared with the existing categorical
  model class on the same structural signatures. That class has objects
  in `Type 1` and homs in `Type`. The free request tree monad sends
  `Type 1` to `Type 1`, so its Kleisli category meets every condition of
  the class with objects in `Type 2` and homs in `Type 1`. The validity
  class is therefore also stated at chosen universes. The native equations
  are sound in it at every universe, and the Kleisli category of a lawful
  Elgot monad is a member one universe above the monad. Over a structural
  older context, captured operands are equal in every model of the class
  one universe up exactly when they are natively equal, with the free
  request tree model as the separating model. The same holds in the
  existing class, with the ordered trace model as the separating model.
  The ordered trace model is a model of the existing ranked room, and
  there the original ordered-exit arrows of two written graphs agree
  exactly when their emitted operands are natively equal. A handled-trace
  model that replays every history satisfies the same captured and ranked
  sentences as these categorical models. A model with one fixed policy
  can satisfy a sentence that is not valid in the class. The free tree
  model is not made a model of the existing rooms, which fix the smaller
  universes.
  [Validity at chosen universes](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Defs.lean) ·
  [Kleisli adapter and comparisons](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Thms.lean) ·
  [Composites in the categorical class](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/CategoricalRegression.lean)
- In the existing categorical ranked room, soundness and completeness are
  stated at the original ordered-exit arrows. In every model of the room,
  two ranked entries have the same ordered-exit arrow exactly when their
  emitted LetCase operands have the same arrow. This uses only the checked
  emitter factorization. Native equations between the emitted operands are
  sound in the supported models of the room: those with coherent
  expression typing, a tensor shared with the value category, and pure
  interpretations of pure primitives. Membership in the room gives
  coherence of region witnesses only, so soundness is not claimed for
  every model of the room. For the finite structural signature the
  ordered trace model is supported, and over a separated bound context it
  reflects native equality. A ranked sentence then holds in all supported
  models exactly when its emitted operands are natively equal, and
  validity is decided at that one model. A bound context is separated when
  it is structural, or when it is a structural older context below any
  input type. On written graphs this validity agrees with validity in all
  handled-trace models, and it is preserved and reflected by injective
  renamings that keep the typed interface. The existing signature reduct
  transfers satisfaction in all models of the room.
  [Supported models and validity](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Defs.lean) ·
  [Soundness and completeness](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Thms.lean) ·
  [Ranked sentences in the room](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/RankedValidityRegression.lean)
- The supported models of the ranked room are closed under reducts along
  relabellings of instruction signatures, which keep source types, target
  types and effects. The existing reduct keeps the type interpretation and
  reads each primitive through the map. Every relabelling is the
  instruction map of a pulled-back signature, where the three equations
  hold by definition. There the arrow of a derivation in the reduct is the
  arrow of the relabelled derivation in the original model, so coherent
  expression typing transports. The shared tensor depends on the functor
  alone, and a pure primitive is sent to a pure primitive with the same
  arrow. The ranked room restricted to supported models is therefore a
  functor from relabellings to rooms, and restricting models commutes with
  the existing ranked signature corridor. Validity in the supported models
  is preserved by every relabelling through this model law. Relabellings
  need not be injective. The regression takes the reduct of the ordered trace model over
  a two-primitive signature: it is a supported model over the
  one-primitive signature that rejects a sentence with an older capture.
  [Relabelling and restricted room](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Reduct/Defs.lean) ·
  [Model law and functoriality](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Reduct/Thms.lean) ·
  [A non-identity reduct](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/SupportedReductRegression.lean)
- The supported models are also closed under the existing pullback along
  signature maps that translate types and effects and keep the type
  formers. Every exact LetIter derivation over the source signature, at
  the empty named context and including iteration, has a derivation of the
  translated term over the target signature with the same arrow in the
  pulled-back interpretation. Coherent expression typing therefore
  transports. The shared tensor depends on the functor alone. A primitive
  that is pure at a source effect marker is pure at its image, and its
  value map transports along the two type equations. The ranked room
  restricted to supported models has a corridor along every such map, from
  a source marker to its image, and restricting models commutes with the
  existing ranked signature corridor. Validity in the supported models is
  preserved. This is a law about model reducts. It does not reflect
  validity from the target signature to the source signature. In the
  regression the source types have an atom, sent to the two-tag sum. The
  pullback of the ordered trace model is a supported model over the source
  signature. Soundness holds there for a derivable sentence with an older
  capture of atom type, and it rejects a sentence whose translated
  operands differ at the ordered trace model.
  [Pullback law and restricted corridor](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/TypeChange/Thms.lean) ·
  [An atom sent to a structural type](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/SupportedPullbackRegression.lean)
- The supported rooms are packaged over type-changing signatures with a
  chosen effect marker. A morphism is an existing type-changing signature
  morphism whose effect map sends the source marker to the target marker.
  The supported corridor along the identity is the identity, and along a
  composite it is the composite, starting the second corridor at the image
  of the marker. Both laws come from the laws of the existing ranked
  corridor, because support of a model is a proposition. The supported
  rooms are a functor from marked signatures to rooms. Forgetting the
  marker and taking the existing ranked room is another, and the inclusion
  of supported models is a natural transformation between them. This adds
  no reflection of validity and no completeness. The regression composes
  an effect map from counts to Booleans with a type map sending an atom to
  the two-tag sum, and carries a captured sentence through both.
  [Marked signatures](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/TypeChange/Marked/Defs.lean) ·
  [Functor and comparison](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/TypeChange/Marked/Thms.lean) ·
  [Composable effect and type changes](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/MarkedSupportedRegression.lean)
- Completeness in the ranked room is extended to signatures with atoms,
  for one class of sentences. The signatures are the structural ones whose
  primitive argument and reply types are built from atoms, unit and
  ordered products. The ordered trace interpretation whose atoms are
  natural numbers has coherent region witnesses and is a supported model
  of the ranked room. It reflects native equality of operands that are
  natively equal to a straight-line term returned at the single exit,
  over one packed product slot. A ranked sentence between such entries is
  valid in all supported models exactly when its emitted operands are
  natively equal, and that one model decides it. Operands with a case on
  a reply, more than one exit, or an older context beside the packed slot
  are outside the class; for them the same reflection is a named
  hypothesis. Translations are treated separately. Native equality and
  validity both move forward along every signature map. Into a complete
  target, a translation reflects native equality of a sentence exactly
  when it reflects validity and the source is complete for that sentence.
  Neither reflection follows from forward transport. In the regression
  two captured atoms are told apart, a request observes their order, and
  a graph and its readback are valid together. Sending the atom to the
  unit type makes the translated sentence between the two captures valid
  while the original is not, so that translation reflects neither
  validity nor native equality. Sending it to the two-tag sum reflects on
  that sentence, and the pullback of the target's trace model rejects it.
  [Atom-bearing definitions](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Defs.lean) ·
  [Completeness and the reflection criterion](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Thms.lean) ·
  [Region coherence with atoms](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Coherence/Thms.lean) ·
  [Captured atoms and two translations](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/AtomTraceRegression.lean)
- The same completeness holds for one branching class with atoms. In a
  tagged signature every primitive takes an argument built from atoms,
  unit and ordered products and replies under one of its ordered tags;
  in the first instance, with one atom under one of two tags. A case
  tree asks a primitive with an argument assembled from the atom slots
  in scope, binds the reply and cases on it. Each arm binds the payload
  atom and keeps the older slots. A leaf returns one atom slot at an
  exit. At an environment that gives distinct tokens to the atom
  slots, two case trees with the same ordered traces are the same term:
  the first logged event fixes the primitive and argument, and the runs
  of both arms at every payload token are contained in the run of the
  node. This reflection is proved for the class and is not a hypothesis.
  A ranked sentence between entries whose emitted operands are natively
  equal to case trees, over older atom captures, is valid in all
  supported models exactly when the emitted operands are natively equal.
  On graphs read back from two case trees that is equality of the trees.
  The ordered trace model with atoms is now defined for every signature
  typed over atoms. Cases on other scrutinees are outside the class. The
  one-exit regression tells apart exchanged arms, the atom
  returned under one tag, the older capture used as the request
  argument, the order of two requests, and a payload used as the next
  request argument.
  [Tagged signatures and case trees](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Defs.lean) ·
  [Separation and completeness](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Thms.lean) ·
  [Branches, returned atoms and request order](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/AtomBranchingRegression.lean)
- The case trees have ordered exits. The exits are a list of atom sorts,
  and a leaf returns one atom slot at one exit of the same sort. Two
  exits may have the same sort. The value a leaf returns is a token under
  the injections of its exit position, so it fixes the position, the sort
  and the token; the token fixes the slot. The separation of case trees
  and the completeness theorem above hold at any such exit list. The
  ranked sentence is at the original ordered exits of the two entries,
  and at the ordered trace model with atoms the ordered-exit arrows of
  two read-back graphs are equal exactly when the trees are the same. No
  repacking or reindexing of exits is involved. With two exits of one atom
  sort, the atom-exit regression tells apart the same capture at a different exit,
  the same payload at a different exit under one tag, and in a nested arm
  the same fresh reply atom at a different exit and a different atom at
  the same exit.
  [Exits and case trees](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Defs.lean) ·
  [Exit reflection](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Thms.lean) ·
  [Two exits of one sort](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/AtomExitRegression.lean)
- The exits of the case trees carry product payloads. The exits are an
  ordered list of types, and a leaf returns a payload at one exit of the
  type of the payload. The payload is assembled from the atom slots in
  scope: an atom slot, the unit, or an ordered pair of payloads. This is
  the existing argument grammar of the straight-line calculus, which has
  exactly one tree for each product of atom slots. The value a leaf
  returns fixes the exit position, the exit type and the payload value,
  and at distinct tokens the payload value fixes the payload tree
  component by component. Two leaves with the same traces at a
  separating environment therefore have the same exit position and the
  same payload tree. The separation of case trees, the completeness
  theorem and the equality of ordered-exit arrows hold at any exit list.
  The atom exits above are the case of atom payloads. Returned payloads
  that contain sums are outside the class. The regression has four exits, with the same product type
  at the first and third. A changed exit alone and a changed product
  alone are each told apart, at a leaf and in a nested arm whose product
  pairs a fresh reply atom with an older capture.
  [Payload exits and case trees](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Defs.lean) ·
  [Leaf reflection](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Thms.lean) ·
  [Product payloads at four exits](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/AtomProductExitRegression.lean)
- The replies of the case trees have finitely many ordered tags with
  tuple payloads. A reply has at least one tag, and each tag carries its
  own ordered tuple of atoms, which may be empty and may differ from tag
  to tag. A request binds the reply, cases on it tag by tag in order, and
  in the arm of each tag unpacks the tuple into atom slots in order. The
  case chain and the unpacking are forced by the reply type, so a tree
  has one shape; a reply with one tag is a request without a case. The
  token induction runs over the tree with the reply or tuple pending at
  the newest slot. A bound reply is compared at every value, and the two
  arms of a case split at the replies of their own tags. A tuple is
  compared at consecutive unused tokens, so every newly bound atom slot
  gets a token that no older slot has. Slots holding a bound reply or a
  longer tuple are not atom slots and do not affect the separation. The
  separation of case trees, the completeness theorem at the original
  product-valued exits and the equality of ordered-exit arrows hold for
  these replies. The two-tag atom replies above are the case of two tags
  with one atom each. Reply payloads with nested products or sums,
  partial or reordered unpacking, and cases on other scrutinees are
  outside the class. The regression has a reply with three tags, an
  atom, nothing and a pair, and a reply with two tags, a pair and an
  atom. It tells apart what is returned under one of three tags, the
  assignment of two behaviours to two tags, the order of the reply atoms
  of a pair, and, in a nested request on a pair component and an older
  capture, which component is used and in which order.
  [Tagged tuple replies and case trees](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Defs.lean) ·
  [Token induction over pending replies](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Thms.lean) ·
  [Three tags and pair payloads](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/AtomReplyRegression.lean)
- The direct spelling of a request case is natively equal to the
  bind-then-case spelling of the case trees. A direct case tree cases on
  a request itself, `case (op f a) l r`, and no slot holds the reply; a
  case tree binds the reply and cases on the bound slot. The native
  LetCase theory has the sequencing law that binds the scrutinee of a
  case, `case e l r = let₁ e (case (bv 0) l↑ r↑)`, with both arms
  weakened past the new slot, and it holds for an effectful scrutinee.
  Applied at every request, under the renaming that moves the slots of
  the direct tree past the reply slots already bound, it gives a native
  equation between a direct case tree and its normal form. No model is
  used for that equation. The normal form has the same requests in the
  same order, the same exits and the same payloads, and it determines
  the direct tree. An operand natively equal to a direct case tree is
  therefore a branching operand, and the completeness theorem applies to
  the direct syntax at the original ordered exits. On graphs read back
  from two direct case trees, validity is equality of the trees. The
  direct trees are those of the two-tag atom replies. The
  regression has a nested direct tree whose inner arm returns a fresh
  reply atom paired with an older capture. Its normal form is checked
  explicitly, with request order and exits kept, and a changed exit, a
  changed component, a changed order and a changed request order are
  each told apart in the direct syntax.
  [Direct case trees and normal forms](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Direct/Defs.lean) ·
  [Native equation and coverage](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Direct/Thms.lean) ·
  [A nested direct tree](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/AtomDirectRegression.lean)
- Every spelling of a request on a tagged tuple reply is covered. A
  spelled tree has three heads for a request: bind the reply, as the case
  trees do; destructure the reply as a pair at the request, when it has
  one tag whose tuple has two or more atoms; or case on the reply at the
  request, when it has two or more tags. After the head the rest of the
  reply is a bound slot, consumed at once and in order as in the case
  trees. The native theory has two sequencing laws, one that binds the
  scrutinee of a pattern let, `let₂ e c = let₁ e (let₂ (bv 0) c↑)`, and
  the one for a case above. Applied at every request under the renaming
  past the reply slots already bound, they give a native equation
  between a spelled tree and its normal form, proved once for all heads
  by one mutual induction. The normal form keeps the requests, their
  order, the exits and the payloads. An operand natively equal to a
  spelled tree is a branching operand, so the completeness theorem
  applies to every spelling at the original ordered exits. On graphs
  read back from two spelled trees, validity is equality of their normal
  forms; two spellings of one tree have the same normal form, so
  equality of the trees is not the criterion. The direct case trees
  above are the spelled trees of the two-tag atom replies with every
  request cased on directly, and their equation is now this one. Arbitrary LetCase
  terms are outside the class. The regression destructures a pair reply
  at its request, then cases on a request whose pair arm is destructured, with
  a fresh atom and an older capture in the nested request and in the
  returned pair; it also cases on a three-tag request at once. Normal
  forms are checked explicitly, and a changed component, a fresh atom
  for the older capture, a changed argument and a changed argument order
  are each told apart.
  [Spelled trees and normal forms](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Direct/Defs.lean) ·
  [Native equations and coverage](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Direct/Thms.lean) ·
  [Pair and case heads](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/AtomSpelledRegression.lean)
- A pure pair destructuring may be interleaved with a later request. In
  a spelled tree, a pending pair of atoms may be held as one slot across
  one later request and destructured after it. The pair is the bound
  reply of a one-tag request or the payload of an arm. The later request
  is assembled from the older atom slots, so it does not use the pair,
  and its reply has one tag with at most one atom. The normal form
  destructures the pair first. The two are related by a commuting
  conversion, `let₁ E (let₂ x B) = let₂ x (let₁ E↑↑ B′)`, for a slot `x`
  of pair type: the pattern let moves in front of the let, `E` is
  weakened past the two components, and in the body the components move
  beneath the binder of the let. This is not an axiom of the native
  theory. It is derived from native typed laws: pure-let beta at a slot
  and at a pair of slots, pair eta at a slot, the sequencing law that
  pulls a pattern let out of the scrutinee of a let, and pair beta. No
  model is used. The later request occurs once, in the same place in
  the order, with the same argument. No case selection is moved across a
  request. The normalization, the native equation and the completeness
  theorem for spelled trees extend to this node. Chains of requests,
  longer tuples, compound replies and replies with several tags are
  covered below. The first
  regression holds the bound pair reply of one request across another
  and returns an old component with the new reply; the held and the
  eager spellings are valid together, and a changed component, a changed
  order and an older capture in place of the new reply are each told
  apart. It also holds the pair arm of a case across a request.
  [Held pairs in spelled trees](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Direct/Defs.lean) ·
  [Commuting equation and coverage](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Direct/Thms.lean) ·
  [A pair held across a request](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/AtomHeldRegression.lean)
- The pair may be held across a chain of requests of any finite length.
  The chain is a sequence of requests, each with a one-tag reply of at
  most one atom, and it ends by destructuring the pair. The dependencies
  are exact. Each request is assembled from the atom slots in scope. The
  held pair is one slot of pair type, not an atom slot, so no request of
  the chain can use it or its components. The replies of earlier
  requests of the chain are atom slots, so later requests may use them,
  and any request may use the older captures. The body may use the two
  components, the replies of the chain and the older captures. The
  normal form destructures the pair first and then asks the same
  requests in the same order. The native equation is proved by induction
  on the chain: the commuting conversion above is applied once for each
  request, at the slot where the pair then sits, so no chain length is
  enumerated. The induction goes through the chain with its final
  destructuring removed, as a term placed by one renaming, which
  commutes with renaming. Ranked validity and equality of ordered-exit
  arrows at the original exits follow as for the other spelled trees. A
  tuple of three or more atoms is held as described in the next entry,
  and a chain request with a compound reply or with several tags in the
  entries after it. No case is moved across a request. The
  regression holds a pair across three requests, where the second takes
  the reply of the first and an older capture, and returns a component
  of the pair with a reply of the chain. The held and the eager
  spellings are valid together with the same ordered-exit arrow, and a
  removed dependency, a changed component, a changed reply, a changed
  order and an older capture in place of a reply are each told apart.
  [Chains with a held pair](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Direct/Defs.lean) ·
  [Chain equation and coverage](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Direct/Thms.lean) ·
  [A pair held across three requests](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/AtomChainRegression.lean)
- Case trees carry a typed renaming action, and with it a right-nested
  tuple of any number of atoms may be held across the same chains. A
  body is renamed along any renaming of its context. A pending tuple or
  reply is renamed along a renaming of the context beneath its pending
  slot. One recursion covers the three kinds of tree. The term of the
  renamed tree is the renamed term, and renaming twice is renaming along
  the composite. Normal forms of spelled trees commute with renaming:
  the normal form along a composite renaming is the normal form along
  the first renaming, renamed along the second, for every spelled
  family. A held tuple of two or more atoms ends its chain by
  destructuring into its first atom and the rest, and the rest is
  pending again: it is unpacked, or held across a further chain whose
  requests may also use the atoms already unpacked. The normal form
  unpacks the whole tuple first and then asks the same requests in the
  same order, with the same arguments. Each request is moved under the
  unpacking of the rest by an operation on the pending case tree that
  renames every body so that the reply slot is newest and binds the
  request in front of it. That operation is natively equal to binding
  the request in front of the pending tree, by induction on the
  unpacking with one commuting conversion for each pattern let, and it
  commutes with renaming before and after. The dependency exclusion is
  unchanged: the held tuple is one slot of product type and no request
  of its chain can use it or its components. Ranked validity and
  equality of ordered-exit arrows at the original exits follow as for
  the other spelled trees. A case inside a chain and holding pending
  tags are outside the class, and compound replies of chain requests
  are covered in the next entry; no case is moved across a request. The regression holds a
  triple across two requests, where the second takes the reply of the
  first and an older capture, and returns an inner component of the
  triple with a reply of the chain. The held and the eager spellings are
  valid together with the same ordered-exit arrow. A removed dependency,
  the other inner component, the first component, an older capture in
  place of the inner component, a changed reply, a changed order and an
  older capture in place of a reply are each told apart. A second tree
  holds the rest of the triple again across a request on its first
  atom.
  [Renaming and binding under a pending tuple](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Defs.lean) ·
  [Renaming laws](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Thms.lean) ·
  [Chains with a held tuple](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Direct/Defs.lean) ·
  [Naturality and coverage](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Direct/Thms.lean) ·
  [A triple held across dependent requests](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/AtomTupleRegression.lean)
- A request of such a chain may have a compound reply. Its reply has
  one tag with any tuple of atoms. It is bound and unpacked in order,
  `let₁ (op g a) (let₂ (bv 0) …)`, and the chain continues under the
  unpacking, so later requests of the chain use the fresh atoms of the
  reply while the held tuple is still one slot. The dependency exclusion
  is unchanged: no request of the chain can use the held tuple or its
  components. The normal form unpacks the held tuple first, then asks
  each request and unpacks its reply right after it, in the same order
  and with the same arguments. Two native equations are added, both
  derived from typed laws and not axioms. Two pattern lets on pair slots
  may be exchanged, `let₂ x (let₂ y B) = let₂ y (let₂ x B′)`. A pattern
  let on an older pair slot moves in front of a bound tuple and the
  pattern lets that unpack it,
  `let₁ E (unpack (let₂ x B)) = let₂ x (let₁ E↑↑ (unpack B′))`, for a
  tuple of any number of atoms, by induction on the tuple with one
  exchange for each pattern let. The binder permutations are not written
  out per tuple length. A telescope is a list of slot types that extends
  a context, and one renaming moves a slot bound after a telescope
  beneath it; the move of two slots is composed from it, and both
  commute with renaming of the context. Moving a binding under the
  unpacking of a pending tuple is generalized from one slot to a
  telescope, here the reply and the slots of its unpacking. Its native
  equation takes the binding by its action on terms and the equation
  that moves a pattern let in front of it, so it does not depend on the
  shape of the binding. Normal forms still commute with renaming, and
  ranked validity and equality of ordered-exit arrows at the original
  exits follow as for the other spelled trees. A reply that is
  destructured at the request or held is outside the class, and replies
  with several tags are covered in the next entry; no case is moved
  across a request. The regression holds a pair across a request with a
  pair reply and then a request on one fresh atom and an older capture,
  and returns a component of the held pair with the last reply. The
  held and the eager spellings are valid together with the same
  ordered-exit arrow. The other fresh atom, an older capture in place of
  the fresh atom, the other held component, a fresh atom in place of the
  last reply, an older capture in place of that reply and a changed
  order are each told apart. A second tree holds a triple across a
  request with a triple reply.
  [Telescopes and binding under a pending tuple](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Defs.lean) ·
  [Telescope laws](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Thms.lean) ·
  [Chain replies of any tuple](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Direct/Defs.lean) ·
  [Interchange equations and coverage](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Direct/Thms.lean) ·
  [A compound reply under a held tuple](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/AtomCompoundReplyRegression.lean)
- A request of such a chain may have a reply with several tags. The
  reply is bound and cased on right after the request,
  `let₁ (op g a) (case (bv 0) l r)`. The first arm unpacks its tuple and
  the other arms case on the remaining tags, and each arm continues its
  own chain, so the chain branches. Every branch ends by destructuring
  the held tuple, and requests of a branch use the fresh atoms of its
  arm and the older captures while the held tuple is still one slot.
  The normal form destructures the held tuple once, before the chain.
  Every request keeps its place and its argument, and every case is
  still on the reply of its request and directly follows it. No case is
  moved across a request: the later request chooses the same tag at the
  same point, and only the pure unpacking of the earlier tuple moves,
  from each arm to before the request. The native equation is
  `case s (let₂ x L) (let₂ x R) = let₂ x (case s L′ R′)` for a slot `s`
  of sum type and a slot `x` of pair type. It is derived from typed
  laws and is not an axiom. A term over a pair slot is the destructuring
  of the slot around the term at the pair of components,
  `K[x] = let₂ x (K[(a, b)])`, by pure-let beta, pair eta and the law
  that pulls a pattern let out of the scrutinee of a let. Under the
  destructuring, case congruence on the same scrutinee and the pattern
  let on a pair of slots in each arm give the equation. The arm
  renamings are typed and are the move of two slots beneath the payload
  slot of the arm, for arms of any payload type. The whole unpacking of
  a held tuple of any length moves out of both arms by induction on the
  tuple, and in front of a request or of the unpacking of a reply by one
  lemma for any binding that moves single pattern lets. The normal form
  of a chain is now built under the full unpacking of the held tuple,
  with the slots of the chain placed beneath that unpacking by one
  renaming of a telescope past a telescope, which commutes with renaming
  of the context. It computes the same normal forms as before; the
  operation that moves a binding under a pending case tree, from the two
  entries above, stays as a checked lemma and is no longer used by the
  normalization. Normal forms commute with renaming, and ranked
  validity and equality of ordered-exit arrows at the original exits
  follow as for the other spelled trees. A case that is not on the reply
  of the request before it and holding pending tags are outside the
  class; a one-tag reply kept packed inside the chain is covered in the
  next entry, and a kept arm payload in the entry after it. The
  regression holds a pair across a request with two tags, a pair and
  one atom. The first arm asks a request on one fresh atom and an older
  capture, and each arm returns a component of the held pair. The held
  and the eager spellings are valid together with the same ordered-exit
  arrow. The other fresh atom, the other held component in the first
  arm, the other held component under the second tag only, an older
  capture in place of the payload of the second tag and a changed order
  are each told apart. A second tree holds a triple across the same
  request.
  [Telescopes past telescopes](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Defs.lean) ·
  [Telescope laws](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Thms.lean) ·
  [Chain replies with several tags](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Direct/Defs.lean) ·
  [Case interchange and coverage](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Direct/Thms.lean) ·
  [A held tuple across a request with two tags](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/AtomHeldTagsRegression.lean)
- Two tuples may be packed at once. Inside a chain with a held tuple,
  the reply of a request with one tag of two or more atoms may stay one
  slot across a subchain of further requests, and is then destructured
  completely; the chain with the older tuple continues after it, so the
  older tuple is still packed when the fresh one is opened. The requests
  of the subchain have one-tag replies that are unpacked at once. They
  are assembled from the atom slots in scope, so they may use older
  captures and the atoms of earlier replies, and neither packed tuple.
  The normal form unpacks the older tuple before the chain and the fresh
  tuple right after its own request. Every request keeps its place in
  the order and its argument. The native equation uses no new law. The
  unpacking of the older tuple moves in front of the unpacking of the
  fresh one by the exchange of pattern lets, and each of the two
  unpackings moves in front of each request and each reply unpacking of
  the subchain by the lemma for bindings that move single pattern lets,
  the older tuple first. Neither tuple length is fixed and no binder
  permutation is written out: two more telescope laws, on weakening past
  two telescopes and past two slots, place the slots. Normal forms
  commute with renaming, and ranked validity and equality of
  ordered-exit arrows at the original exits follow as for the other
  spelled trees. Destructuring the older tuple before the fresh one is
  outside the class. Requests with several tags, further kept tuples
  and kept arm payloads inside such a subchain are covered in the next
  entry; no case is moved across a request. The regression holds a
  pair, keeps a second pair
  packed across a request that is asked while both are packed, opens the
  second pair, asks a request on one of its atoms and an older capture,
  opens the first pair, and returns one component of each. The chain and
  the eager spelling are valid together with the same ordered-exit
  arrow. The other component of the older pair, the other component of
  the fresh pair, the other fresh atom as an argument, a reply or an
  older capture in place of a fresh component, and the two components
  exchanged are each told apart. A second tree keeps a triple packed
  under a held pair.
  [Kept tuples in chains](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Direct/Defs.lean) ·
  [Two-hold equation and coverage](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Direct/Thms.lean) ·
  [Telescope laws](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Thms.lean) ·
  [Two tuples packed at once](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/AtomTwoHeldRegression.lean)
- Any number of tuples may be packed at once, with one grammar. The
  chains of the six entries above are now one family indexed by a stack
  of packed tuples, newest first; there is no family per number of
  holds, and the earlier families are removed. A chain asks a request
  and binds its reply; destructures the newest tuple of the stack by one
  pattern let, into its first atom and the rest; drops a newest tuple
  with at most one atom; or, with the stack empty, continues with any
  spelled tree. The reply of a request is pushed on the stack. A reply
  with several tags is cased on right after its request, each arm
  pushes the payload of its tag, and each arm continues its own chain.
  Unpacking a reply at once is destructuring it right away, and keeping
  it packed is asking further requests first, so a kept reply and a kept
  arm payload are the same construction. In this entry tuples are
  opened newest first; any order is covered in the next entry. No
  request can use a packed tuple of two or more atoms or its
  components before they are destructured. The normal form unpacks
  every tuple right after the request or the case that binds it and
  keeps every request, with its argument, and every case in place: a
  case is still on the reply of its request and directly follows it. No
  new native law is used. The existing pair and case interchanges are
  lifted once more, by induction on the stack: the unpackings of every
  packed tuple move in front of any binding that moves single pattern
  lets, and out of both arms of a case on a slot. A request, the
  unpacking of a tuple and a single pattern let are such bindings. The
  binder permutations are renamings of a context under the unpackings
  of a stack, defined by recursion on the stack from the telescope
  renamings: weakening past the stack, lifting under it and moving a
  telescope beneath it, with their laws. No tuple length and no stack
  depth is fixed. Normal forms commute with renaming, and ranked
  validity and equality of ordered-exit arrows at the original exits
  follow as for the other spelled trees. The earlier regressions are
  restated in the one grammar and keep their normal forms, so it
  specializes to one and two holds. Outside the class: a request whose
  reply is destructured or cased on at the request itself while a tuple
  is packed; and, in this entry, a reply
  with several tags kept as one slot. Delaying its inspection across one
  request is covered two entries below. The regression packs three pairs at
  once, asks a request while all three are packed, opens the newest,
  asks a request on one of its atoms and an older capture, opens the
  other two, and returns a component of the oldest and of the middle
  pair. The chain and the eager spelling are valid together with the
  same ordered-exit arrow. The other component of each of the three
  pairs, a reply in place of a component, and the two returned
  components exchanged are each told apart. A second tree keeps the
  pair payload of one tag of a two-tag reply packed across a request
  while an older pair is held.
  [Stacks of packed tuples](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Defs.lean) ·
  [Stack laws](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Thms.lean) ·
  [Chains over a stack](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Direct/Defs.lean) ·
  [Indexed interchange and coverage](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Direct/Thms.lean) ·
  [Three tuples packed at once](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/AtomStackRegression.lean)
- Packed tuples may be opened in any order. The grammar of the entry
  above gets one constructor and no new family. A typed selection names
  any tuple of the stack, with the atoms of the selected tuple and the
  stack of the others; selecting moves that tuple to the top of the
  stack and does not change the term. The pattern let of a chain then
  opens the selected tuple while the newer and the older tuples stay
  packed. The normal form is unchanged in shape: every tuple is unpacked
  right after the request or the case that binds it, and every request,
  with its argument, and every case stays in place. No effect is
  reordered. The native step is a selection interchange for eager
  unpacking: unpacking a stack with the selected tuple innermost is
  natively equal to unpacking it in the order of the stack, with the
  slots of the selected unpacking moved to their place. It is proved by
  induction on the selection, exchanging the selected unpacking with the
  unpacking of each newer tuple by the lemma for bindings that move
  single pattern lets; no new native law is used. A permutation of the
  stack is a sequence of selections. The renaming along a selection is
  defined by recursion on the selection from the renaming of a telescope
  past a telescope; it commutes with renaming of the context and with
  weakening past the stack. Normal forms commute with renaming, and
  ranked validity and equality of ordered-exit arrows at the original
  exits follow as for the other spelled trees. Delayed inspection of a
  reply with several tags is covered in the next entry. The regression
  packs three pairs, selects and
  opens the oldest while the two newer pairs stay packed, asks a request
  on one opened component and an older capture, then opens the newest
  and the middle pair, and returns a component of each. The chain and
  the eager spelling are valid together with the same ordered-exit
  arrow. The other opened component or an older capture as the argument,
  the other component of the newest or of the middle pair, a component
  of the oldest pair in place of one of the middle pair, and the two
  returned components exchanged are each told apart. A second tree opens
  the three pairs oldest first, the reverse of their binding order, and
  is one sentence with the first.
  [Selections of a packed tuple](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Defs.lean) ·
  [Selection laws](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Thms.lean) ·
  [Selecting in a chain](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Direct/Defs.lean) ·
  [Selection interchange and coverage](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Direct/Thms.lean) ·
  [The oldest of three opened first](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/AtomSelectRegression.lean)
- The inspection of a reply with several tags may be delayed across one
  later request: `let₁ (op g a) (let₁ (op h b) (case s l r))`, where `s`
  is the slot of the reply of `g`. The stored reply is a slot of sum
  type and not an atom slot, so `h` cannot read it. `h` is one request
  for all tags, assembled from older captures, and the case on `s`
  directly follows it. In each arm the payload of the tag is pushed on
  the stack and the reply of `h` is pending, so the arm continues as the
  bound reply of `h` does. The grammar of the entries above gets one
  constructor for the delayed request and one small family for the arms
  of the delayed case; a chain may now also start with the stack empty.
  The normal form inspects the reply right after `g` and writes `h` once
  in each arm. The native equation is
  `let₁ E (case s L R) = case s (let₁ E↑ L′) (let₁ E↑ R′)` for a slot `s`
  of sum type, where `E` is typed without the payload. It is derived
  from typed laws and is not an axiom: a term over a sum slot is the
  case on the slot around the term at each injection,
  `K[s] = case s (K[inl a]) (K[inr b])`, by pure-let beta, sum eta and
  the law that pulls a case out of the scrutinee of a let; case beta at
  the injection then removes the inner case. Only the pure tag test
  moves. The request `h` is written once on the left and once in each
  arm on the right, and on every run exactly one arm is taken, so `h`
  is asked once on both sides, after `g` and before the requests of the
  arm. No two requests are exchanged and none is added or removed on
  any run. The lift goes through the stack grammar: the unpackings of
  the packed tuples move out of both arms as before, and normal forms
  commute with renaming. Ranked validity and equality of ordered-exit
  arrows at the original exits follow as for the other spelled trees.
  In this entry the delay is across exactly one request. A finite
  prefix of requests and pattern lets is covered in the next entry. The
  regression asks a request
  with two tags, then a request on an older capture, and only then
  cases on the first reply. The delayed chain and the eager spelling,
  which cases at once and writes the later request in each arm, are
  valid together with the same ordered-exit arrow. A changed argument of
  the later request, a changed component under the first tag and a
  changed order under the second tag are each told apart, so both
  branches are observed. An eager tree whose arms ask different requests
  is told apart from the delayed chain. A second tree delays the
  inspection under a held pair.
  [Delayed cases in chains](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Direct/Defs.lean) ·
  [Sum-slot equations and coverage](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Direct/Thms.lean) ·
  [A reply inspected after a later request](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/AtomDelayedCaseRegression.lean)
- The inspection may be delayed across a finite prefix. Between the
  request with several tags and the case on its reply there may be any
  number of requests, each with its reply bound, and pattern lets on
  tuple slots. A request of the prefix is assembled from the atom slots
  of the context in which the stored reply has sum type. So it may use
  older captures and the atoms of earlier replies of the prefix, opened
  by pattern lets of the prefix, and neither the stored reply nor its
  payload. The prefix is a typed shape with two specializations, one
  for the first tag and one for the remaining tags: the same prefix
  weakened past the payload, followed by the arm with the payload
  beneath the slots of the prefix. The shape computes the terms of the
  specializations. The finite-prefix equation is
  `P[case s L R] = case s (P↑[L′]) (P↑[R′])`, proved by induction on the
  prefix with the equation that moves a case in front of a binding at
  each request and the equation that moves a pattern let out of both
  arms of a case at each pattern let. No effect interchange is assumed
  and no law is added: the requests of the prefix keep their order, and
  on every run each is asked once. The grammar gets one constructor,
  which takes the shape and the two specializations as trees of the
  grammar; their terms must be the ones the shape computes. The normal
  form is that of the eager tree, with the case right after its request
  and a copy of the prefix in each arm. The native equation, naturality
  under renaming, ranked validity and equality of ordered-exit arrows at
  the original exits follow, sharing the proof of the eager case. For
  three or more tags the specialization to the remaining tags is again
  a delayed tree. The constructor takes its specializations as given
  trees and takes the two term equations as proofs; the next item
  computes them for two tags. A prefix that branches, with a case of its
  own, is added to the shape in a later item. The
  regression delays a two-tag reply across two requests, where the
  second takes a component of the reply of the first, opened by a
  pattern let of the prefix, and an older capture. The delayed tree and
  the eager spelling are valid together with the same ordered-exit
  arrow. The removed dependency, a changed component under the first
  tag and a changed component under the second tag are each told apart.
  [Prefix shapes and deferred cases](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Direct/Defs.lean) ·
  [Finite-prefix equation and coverage](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Direct/Thms.lean) ·
  [A reply inspected after two dependent requests](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/AtomPrefixRegression.lean)
- Spelled trees have a typed renaming action, and with it the
  specializations of a delayed case are computed. The action is defined
  on all the spelled families at once: trees in body position, heads of
  requests, pending replies and tuples, chains over a stack, their bound
  replies, the arms of a case delayed across one request, and the shape
  of a deferred prefix. The result is a tree of the same family over the
  target context together with the equation that its term is the renamed
  term, so no tree is transported along an equation; a chain is renamed
  onto given slots of its stack with a proof that they are the renamed
  slots. The normal form of the renamed tree along a renaming is the
  normal form of the tree along the composite, so ranked validity
  between two renamed trees is equality of the normal forms along the
  renaming. A finite nonbranching prefix is a family of its own:
  requests whose replies have one tag and are pushed on the stack,
  pattern lets on the top tuple, and selections. From a prefix and the
  arm of a tag at its end, with the payload newest and on top of the
  stack, the specialization is computed as a tree: at each slot of the
  prefix the arm built so far is renamed past that slot by the action,
  and the payload is selected back to the top of the stack. The shape of
  the prefix is computed as well. One definition then builds a reply
  with two tags inspected after the prefix from the prefix and the two
  arms alone; it is the checked constructor of the previous item on the
  computed shape and trees, so every theorem about the grammar applies.
  Its term is natively equal to the case on the reply slot around the
  two computed specializations, and its normal form is the normal form
  of the eager spelling. No law is added and no requests are exchanged.
  This definition has two tags; the next item removes that limit. Its
  prefix does not branch. The
  regression builds the delayed tree of the previous item from its
  prefix of two dependent requests with the pattern let between them and
  from its two arms. It has the term of the original tree, the normal
  form of the eager spelling written by hand, and the same ordered-exit
  arrow. The removed dependency and a changed component under either tag
  are told apart, and a selection in the prefix changes nothing. Renamed
  into a context with one more capture, the tree has the renamed term
  and the renamed normal form, and the renamed trees are valid together
  there.
  [Renaming action and computed specializations](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Direct/Renaming/Defs.lean) ·
  [Normal forms and coverage](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Direct/Renaming/Thms.lean) ·
  [A delayed case built from its prefix and its arms](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/AtomPrefixBuiltRegression.lean)
- The delayed case is built from one prefix and the original arms for
  any number of tags. A prefix has a renaming action of its own. The end
  context of a prefix is not an input, so the renamed prefix comes with
  its end context, its end slots and the end renaming from the end of
  the prefix into the end of the renamed prefix. The end renaming
  commutes with the weakenings of the two prefixes, and the term of the
  renamed prefix around a term renamed along the end renaming is the
  renamed term of the prefix. The compatibility with specialization is
  `P.special Z e = (P under Z)[e with Z moved beneath P]`: the
  specialization term of a prefix at a payload slot is the term of the
  prefix placed under that slot, around the term at the end with the
  payload sent to its weakened slot and the other slots sent along the
  end renaming. It is proved for every renaming of the context with the
  payload newest, so that the induction renames each prefix once and
  never composes two renamed prefixes. The arms of the remaining tags
  are a spine: the eager cases on the slot of the remaining tags at the
  end of the prefix, each arm with the payload of its tag newest and on
  top of the stack. The specialization to the remaining tags is computed
  by recursion on that spine. With one tag left it is the specialization
  to that tag. With more it is again a delayed case: the prefix is
  placed under the slot of the remaining tags, the arms are moved
  beneath it by the renaming action on trees, the first is specialized,
  and the recursion continues with the renamed prefix and the moved
  arms. Its term is the specialization term by the compatibility
  equation, which is what the checked constructor asks for. So one
  definition takes the prefix, the arm of the first tag and the spine of
  the other arms, and returns the checked delayed case with the shape
  and all specializations computed, at every level of the spine. Its
  term is natively equal to the case on the reply slot around the
  computed specializations, its normal form is that of the eager
  spelling on them, and with two tags it is the definition of the
  previous item. No law is added and no requests are exchanged. The
  prefix of this definition does not branch and its requests have
  replies with one tag; the next item has a branching prefix.
  There is no general theorem that the computed specializations are the
  trees one would write by hand for the eager spelling; that is checked
  on the instance. The regression has a reply with three tags, carrying
  a pair, one atom and nothing, inspected after two dependent requests
  with the pattern let between them. From the prefix and the three arms
  alone, the tree has the original term with the nested case, and the
  same normal form as the eager spelling written by hand with the prefix
  repeated in three arms. The two terms are natively equal, the two
  trees are valid together, and they have the same ordered-exit arrow at
  the original exits. The removed dependency and a changed component
  under each of the three tags are told apart. The renaming action on
  trees goes through both nested delayed cases and gives the renamed
  normal form.
  [Prefix renaming](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Direct/Renaming/Defs.lean) ·
  [Compatibility with specialization](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Direct/Renaming/Thms.lean) ·
  [Tag spines and the general constructor](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Direct/Spine/Defs.lean) ·
  [Native equation and coverage](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Direct/Spine/Thms.lean) ·
  [Three tags after two dependent requests](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/AtomPrefixSpineRegression.lean)
- The prefix may branch. While a reply with two tags is stored as one
  slot, the prefix may ask a request and case on its reply at once, and
  each arm continues on its own. The scope is a tree-shaped prefix with
  branch-specific continuations: every path ends in its own inspection
  of the stored reply, with its own two arms. The arms of a branch are
  not joined and no continuation is shared between them; a term in which
  two branches meet again before the stored reply is inspected is not of
  this form. The native step is
  `case y (case s L₁ R₁) (case s L₂ R₂) = case s (case y L₁′ L₂′) (case y R₁′ R₂′)`
  for two slots of sum type, with the payload of `s` moved beneath the
  payload of `y` in the four arms. Both tag tests are pure and no
  request is moved. It is not an axiom: it follows from the equation
  that splits a term on a slot of sum type, case beta at an injection
  and pure-let beta, as the equation that moves a case in front of a
  binding does. The checked shape of a prefix gets a case on a slot of
  sum type with a shape in each arm, and the finite-prefix equation
  `P[case s L R] = case s (P↑[L′]) (P↑[R′])` holds for these trees by
  the same induction, with the new step at a case. In the
  specializations the case on the branching reply is kept under the
  payload and each of its arms is the specialization of that arm, so on
  each path the requests are the ones written on that path, in their
  order, and each is asked once. The checked constructor of the grammar
  takes such a shape unchanged, so the native equation with the normal
  form, naturality, ranked validity and equality of ordered-exit arrows
  at the original exits follow as before. The original input is one
  tree over the stack: requests, pattern lets, selections, branches on
  the reply of a request of the tree with any number of tags, and at
  each leaf the case on the stored slot with the two arms of that leaf.
  No request and no scrutinee of the tree reads the stored reply, since
  requests are assembled from atom slots and a branch cases on the reply
  bound just before it. From the tree alone the shape and the two
  specializations are computed; at a branch both arms are specialized,
  renamed beneath the reply slot by the renaming action, and the payload
  is selected back to the top of the stack. One definition returns the
  checked delayed case. Limits: the stored reply has two tags here, and
  there is no general theorem that the computed specializations are the
  trees one would write by hand. The regression has one binary branch.
  After the stored request, a second request is asked and cased on; one
  arm asks a request on the payload of its tag, the other destructures
  its payload and asks the same primitive on a capture; each arm then
  inspects the stored reply with its own arms. From the tree alone it
  has the original term and the same normal form as the eager spelling
  written by hand, with the branching request asked and cased on in each
  arm of the stored reply. The two terms are natively equal, the trees
  are valid together, and they have the same ordered-exit arrow at the
  original exits. Changing the request after the branching reply,
  changing an arm of the first stored tag and changing an arm of the
  second stored tag are each told apart. The renaming action goes
  through the tree-shaped shape.
  [Case exchange and the tree-shaped prefix equation](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Direct/Thms.lean) ·
  [Trees with computed specializations](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Direct/Branch/Defs.lean) ·
  [Native equation and scope](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Direct/Branch/Thms.lean) ·
  [A stored reply after one binary branch](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/AtomBranchPrefixRegression.lean)
- A shared join before the stored reply is inspected is expanded into
  the tree-shaped prefix. A join is a let whose bound term is a case:
  `let₁ (case y A B) K`. The two arms of a branch each compute a value
  of one type, and one continuation `K`, written once, receives it. The
  join-inlining equation is
  `let₁ (case y P₁[v₁] P₂[v₂]) K = case y (P₁[K[v₁]]) (P₂[K[v₂]])`,
  where each arm is a finite nonbranching prefix around the slot it
  supplies and `K[v]` is the continuation with its newest slot renamed
  to that slot. It is a consequence of laws the native theory already
  has: the sequencing law that pulls a case out of the bound term of a
  let, the sequencing laws that move a request and a pattern let out of
  the bound term of a let, and pure-let beta at a slot. No exchange law
  is used. No request moves past another request or past a case: on each
  path the requests of the arm come before the requests of the
  continuation, as in the join. The typed node is the bound reply of a
  request with two tags whose arms feed one continuation. Each arm is a
  prefix that ends with a tuple of the joined type on top of its stack
  and leaves the older tuples in place; the continuation is a tree of
  the previous item with that tuple newest and on top of the stack, so
  it may use the joined payload, ask requests, branch again, and it
  inspects the stored reply at its leaves. The expansion keeps the
  context and the exits: it is the case on the reply with, in each arm,
  the prefix of the arm followed by the continuation renamed into the
  arm by the renaming action on trees. It is a tree of the previous
  item, so with the stored reply above it, it is the checked delayed
  case. Ranked validity is transferred along the native equation: the
  graph read back from any typed term that is natively equal to a
  spelled tree, at the original ordered exits, is valid together with
  the graph of a spelled tree exactly when the two trees have the same
  normal form, and they then have the same ordered-exit arrow. So the
  graph of the joined term is decided on its expansion. The scope is one
  binary branch feeding one continuation, with a stored reply of two
  tags. Arms that branch before the join, a joined value that is not a
  slot, and joins of more than two arms are not covered. The regression
  asks a request after the stored one and cases on its reply; one arm
  asks a further request and supplies its reply, the other supplies a
  component of its payload; the continuation asks a request on the
  joined atom and then inspects the stored reply. The joined term and
  its expansion are natively equal, and so are the joined term and the
  eager spelling written by hand without a join. The graph read back
  from the joined term and the graph of the eager spelling are valid
  together with the same ordered-exit arrow. Supplying the payload
  instead of the reply in the first arm, with the same requests, is told
  apart, and so is a changed arm of the stored reply in the
  continuation.
  [Join nodes and their expansion](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Direct/Join/Defs.lean) ·
  [Join inlining and ranked transfer](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Direct/Join/Thms.lean) ·
  [A join before the stored reply](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/AtomJoinRegression.lean)
- The spelled grammar is connected to a written source graph. The
  source level of the ranked sentences is the checked captured table: a
  flat acyclic graph whose rows have one block parameter each, read the
  ambient captures and their own packet, and end in a jump or a case,
  with ordered exits. A join is a row that several rows jump to, and its
  block parameter is the phi. The emitted operand of an entry of such a
  table is its checked readback, which unfolds a join row once under
  each predecessor. When that readback is natively equal to a spelled
  tree, the ranked theorems apply to the source graph itself: a sentence
  between two entries whose readbacks are natively equal to spelled
  trees is valid, at the original entries and original ordered exits,
  exactly when the two trees have the same normal form, and the ordered
  trace model with atoms decides it. The entries may be entries of
  written tables or of graphs realized from terms. The source diamond of
  the regression is written by hand as a table of four rows over two
  captures; it is not read back from a LetCase term. Its entry asks the
  stored request, a classifier row asks a second request and cases on
  its reply, one predecessor row asks a third request and passes its
  reply to the join, the other predecessor passes its payload on, and
  the join row, written once, asks a request on its block parameter and
  then cases on the stored reply. The stored reply is live in every row
  and is passed in the packets. Its readback is computed row by row and
  is an explicit term with the join row in both arms. That term is
  natively equal to the expansion of the join node of the previous item,
  hence to the joined term with the continuation written once and to its
  normal form. The derivation has twenty-five steps: the sequencing laws,
  case beta at an injection, pure-let beta, and the derived equation for
  a pattern let on a pair of slots. No law is added and no request moves
  past another request. So the source graph, the eager spelling written
  by hand, the tree of the expansion and the graph realized from the
  joined term are valid together, and the source graph and the eager
  spelling have the same original-entry, original-exit arrow. A second
  source graph differs only in the value its first predecessor passes to
  the join, its own payload in place of the reply, with the same
  requests on every path. The two source graphs are told apart, in
  ranked validity and in their arrows. Two interface limits are stated.
  The native equation between the readback of a table and a tree is
  given per table; no theorem computes it from the shape of the table.
  And the existing theorem that readback commutes with linking two
  written graphs, which would let a later graph read the stored reply as
  a positional capture, is proved for the finite structural signatures
  over the types without atoms, through their finite separator, and is
  not available for the signatures with atoms; this is why the stored
  reply is passed in the packets. The named graphs of the flat
  three-address syntax elaborate to the scoped flat syntax; this item
  writes the diamond directly as a captured table, and the next item
  translates a delimited fragment of the scoped flat syntax to checked
  captured tables.
  [Source graphs and spelled trees](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/Categorical/Ranked/Atoms/Branching/Direct/Source/Thms.lean) ·
  [A written source diamond](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/AtomSourceDiamondRegression.lean)
- A delimited fragment of the scoped flat graphs is translated to
  checked captured tables, so the source diamond can be a named graph.
  A checked captured table already has a flat image; this is the other
  direction. It is defined on the existing typed witness of a flat
  graph, which gives every literal operand its typing. A flat block is
  in the fragment when it is a row: a line of lets that ends in one
  jump, or a line of lets that ends in one case whose two arms are lines
  of lets ending in one jump. A line becomes a jump row whose operand is
  the lets around the jump argument, as one term. A case becomes a case
  row whose operand is the lets around the case with each arm wrapped in
  the injection of its side, so that it computes the packet of the arm
  it selects. The entry must be a line that jumps to the first block; it
  becomes the entry operand. The captured context, the block parameters,
  the order of the blocks and the ordered exits are kept. Every row
  jumps to the labels of its flat block, in order: a block at the same
  index, an exit at the same position. So the local targets of the table
  are those of the flat graph, and the rank check of the flat graph is
  the check of the table. A block with a case inside an arm of a case,
  or with lets after a nested case, is not a row, and the translation is
  not defined on it; it is not a translation of all flat graphs. The
  operands are folded, so the flat image of the table is not the flat
  graph itself; the next item proves that the two readbacks are natively
  equal all the same. The instance is a named
  three-address graph with block parameters: an entry and five labelled
  blocks, where two blocks jump to a join block whose parameter is the
  phi, with a request before the join and a request on the joined value
  after it, and the stored reply inspected in the join block. Named
  blocks do not see the captures of the entry, so every live value is
  passed in the parameters. The existing elaboration takes the named
  graph to a scoped flat graph. Its typed witness is in the fragment,
  and the table is the translation of that witness, with its check
  obtained from the rank check of the flat graph; no table is written by
  hand. The checked readback of the table is computed and is natively
  equal, by the same existing laws, to the expansion of the join node,
  to the joined term and to its normal form. The existing flat readback
  of the same witness is computed as well and is natively equal to the
  readback of the table. The ranked theorems for entries then apply: the
  table of the named graph and the tree of the expansion are valid
  together with the same original-entry, original-exit arrow, and a
  second named graph, which differs only in the value one predecessor
  passes to the join, gives a table that is told apart. The atom
  primitives and the captures did not obstruct the example: the named
  syntax has primitives applied to variables, pairs and unit, and the
  captures are passed in the first packet.
  [Rows of a flat graph and the translation](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Reverse/Flat/Fragment/Defs.lean) ·
  [Jumps, local targets, the rank check and the readback](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Reverse/Flat/Fragment/Thms.lean) ·
  [A named block-parameter diamond](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/AtomNamedDiamondRegression.lean)
- The translation of the delimited fragment preserves the native
  readback, for every witnessed flat graph in the fragment and not only
  on instances. At a fixed captured context, fixed ordered exits and a
  fixed typed witness, the readback of the checked table is natively
  equal to the term that `FlatLetCase.compile` already gives the flat
  graph. The two rank checks are the hypotheses they were: the rank
  check of the flat graph for its compile and the check of the table for
  its readback, and the second still follows from the first. The proof
  is a local row simulation and two inductions. Fix any continuation for
  every block, over the captured context and the packet of the block.
  The flat compile of a block around that vector, weakened along a
  scope, is natively equal to the table compile of its row at that
  scope, whenever the table continuations agree with the vector at every
  scope. For a line, the lets move out of the bound jump argument by the
  sequencing laws. For a fork, the lets move out of the scrutinee, the
  case of the two injections is sequenced before the case on the packet,
  each arm reduces by case beta at its injection, and the continuation
  of each label is renamed beneath the payload binder; a jump to an exit
  is the let of its tag, by case beta and case eta. The blocks follow by
  induction on the checked rank of the table, with the flat compiles of
  the blocks as the vector, and the entry is a line into the first
  block. Only derived laws of the native theory are used, and no bound
  term has to be pure. On the named diamond the equation of the previous
  item is now an instance, and the second named graph, whose flat
  readback was not computed, gets the same equation and so reaches the
  expansion of its join from the flat term. The fragment is not widened:
  a block that is not a row has no table. The statement is native
  equality of terms. The flat term is not itself an entry of the ranked
  institution, so the ranked statements remain statements about the
  table.
  [Row simulation and readback of the table](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Reverse/Flat/Fragment/Thms.lean) ·
  [Proofs](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Reverse/Flat/FragmentReadback.lean) ·
  [Instances on the named diamond](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/AtomNamedDiamondRegression.lean)
- The same diamond is written in the existing predecessor-indexed φ
  syntax, and its results are obtained from that source. The φ graph has
  an entry and five blocks; `join` has the φ of the diamond, with one
  operand for each of its two predecessors, and the stored reply is read
  where it is inspected, with no φ. The existing ordered-exit check
  accepts it at the two declared exits. The existing lowering transposes
  the φ rows into packets, versions the registers and elaborates to a
  scoped flat graph at the same two captures. That lowered graph is not
  the named graph of the earlier item: every edge also carries a record
  of the registers that blocks read, and every block takes its packet
  and the record apart with pattern lets. It has the same blocks at the
  same indices and the same exits at the same positions, and each of its
  blocks is still a row. So its typed witness is in the fragment and its
  table is the translation of that witness: the rank check of the
  lowered graph gives the check of the table, the rows jump to the
  labels of the lowered blocks in order, and by the readback theorem the
  readback of the table is natively equal to the term the lowered graph
  already has. No table is written by hand and no readback of the table
  is computed. The comparison with the named graph is a general lemma
  about administrative moves. A value is a bound variable, unit or a
  pair of values. One pass replaces every let of a value, and every
  pattern let of a pair of values, by its body with the values
  substituted; a pass, and any number of passes, gives a natively equal
  term, by pure let beta and pair beta, when products of types are
  injective. The abstract type formers do not state that, so it is a
  hypothesis, and the concrete types have it. Five passes take the term
  of the lowered graph to the tree of the named graph before the reply
  of `test` is named, and one sequencing law names it. So the table of
  the φ graph and the table of the named graph have natively equal
  readbacks, they are one ranked sentence, and they have the same
  original-entry, original-exit arrow. The second φ graph differs only
  in the operand of the φ of `join` on one edge; its table is told apart
  from the first, as a ranked sentence and as an arrow. The limit is in
  how values cross edges. Here a value that crosses one edge is a φ
  operand of its target, also when the target has one predecessor. The
  φ syntax also lets a block read a register that an earlier block
  defined, and the check accepts that graph; but the lowering carries
  such a register in the record of every edge, including the edge from
  the entry, where it is read at its initial version. The elaboration
  therefore rejects that graph at the two captures and accepts it at
  six, with a capture for each such register; the next item removes the
  extra captures by a normalization of the φ graph. The typed witness of
  the lowered graph is still supplied, and the fragment is not widened.
  [Administrative moves](../../../Silmaril/SSA/Isotope/LetCase/Administrative/Defs.lean) ·
  [They keep the native meaning](../../../Silmaril/SSA/Isotope/LetCase/Administrative/Thms.lean) ·
  [The φ diamond](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/AtomNamedDiamondRegression.lean)
- A φ graph in which blocks read registers that earlier blocks defined
  is normalized before the existing lowering, so that no capture is
  added. The existing data does not say what an edge has to carry: the
  arrival certificate lists the registers that are available at a block,
  and the versioning collects one support of free reads for the whole
  graph and carries all of it on every edge. So the normalization takes
  a table, with the registers that each block is to receive. A block
  gets one more φ row for each of them. Its destination is a copy of the
  register that belongs to the block, and its operand for a predecessor
  is the register as that predecessor reads it: the copy of the
  predecessor if it has one, the register itself otherwise. The block
  then reads its copy, and the original registers keep their
  definitions. The normalized graph has the same blocks at the same
  labels, the same jumps and the same exit partition. It also has the
  same run. For the independent φ evaluator, which reads every φ operand
  in the store of the predecessor, the normalized graph runs like the
  original graph on the original part of its input, whatever the copies
  hold at the start, in any monad with lawful iteration, when no block
  defines a register that it receives; that condition is a check. With
  the existing theorem for the lowering, the lexical run of the lowered
  normalized graph is the φ run of the original graph. The elaborator is
  not changed. On the diamond, `reply`, `payload` and `leaf` receive the
  registers they read, and the stored reply and the two captures are
  left as they are. The existing check accepts the normalized graph, and
  the existing lowering elaborates it at the two captures. Its lowered
  graph is equal to the lowered graph of the φ graph with explicit rows,
  because the two differ in the names of registers only and the scoped
  flat syntax has none. So it has the same typed witness and the same
  checked table, and with them the two-capture entry, the ordered exits,
  the rank, the readback and the ranked arrow of the previous item; the
  graph with the changed φ operand gets the other table, and the two
  arrows differ. In this item the table is supplied; the next item
  computes it. No theorem says that a table makes the lowered graph
  elaborate at given captures, which is checked by running the existing
  elaborator; and the arrival certificate is stated again for the names
  of the normalized graph. The statement is about φ graphs as written,
  with no claim that every such graph has a table.
  [Forwarding registers through φ rows](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Phi/Forward/Defs.lean) ·
  [It keeps the run](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Phi/Forward/Thms.lean) ·
  [The direct diamond](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/AtomNamedDiamondRegression.lean)
- The forwarding table is computed from the φ graph, its declared exits
  and its declared inputs, by the demand of each block on its edges and
  not from a support of the whole graph. The demand is read off the
  existing routes of a block, which list the reads and definitions of
  each path through the block in order: its φ destinations, its body,
  and at the end the φ operands that the block supplies on that edge, or
  the payload of an exit. A route that jumps to a block also needs the
  demand of that block. Walking a route backwards, a read adds its
  registers and a definition removes them, so the demand of a successor
  stops at the definitions of the block. The registers a block defines
  and the declared inputs are then left out: the captures of the entry
  are never forwarded. The demand is computed by as many rounds as there
  are blocks. The inferred table passes the check of the normalization
  when the labels of the blocks are distinct, which the normalization
  check of φ graphs includes; so with it the normalized graph has the
  run of the original graph. That validates the table and is proved for
  every graph. Whether a table keeps the entry is a separate statement,
  about any table. A table is closed when the existing check accepts the
  normalized graph with every block arriving with the declared inputs
  only: on each path through a block, every read is then of an input, a
  φ destination of the block or an earlier definition of the block. The
  entry is kept when the lowered and versioned entry reads no register
  at its initial version except the declared inputs. Both are decidable,
  and a closed table keeps the entry. The proof is about the record of
  the versioning, which carries on every edge the registers that some
  lowered body reads freely. A lowered block binds its φ destinations
  from its packet, so under the closed check its free reads are the
  packet and inputs; the entry is in scope over the inputs in the same
  way; so every record holds declared inputs only, and the versioned
  entry reads its operands and the record at the initial version of
  inputs. This is proved for any φ graph that the existing check accepts
  with every block arriving with the given registers only, and it does
  not depend on how the table was found. It is a statement about initial
  reads: it does not say that the lowered graph elaborates or is typed
  at given captures, and it does not say that the inferred table is
  closed. Small graphs mark the edges of the hypothesis: a φ operand on
  the edge from the entry is an initial read, so it has to be declared;
  a jump to a label that is neither a block nor a declared exit, and a
  declared input that is defined again, are not closed. On the direct
  diamond and on the graph with the changed φ operand, the inferred
  table gives `classify` and `join` the stored reply, `reply` and
  `payload` their value and the stored reply, and `leaf` its two values.
  It is closed, the entry is kept, and the existing lowering elaborates
  at the two captures; the record on every edge now holds the two
  captures only. The lowered graph has the jumps of the named graph and
  a typed witness in the fragment, and the readback theorem, the
  administrative moves and one sequencing law take the readback of its
  table to the tree of the named graph. So its table has the ranked
  arrow of the named table and of the table of the φ graph with explicit
  rows, and the two direct graphs are told apart. Leaving the stored
  reply to the record as well gives the registers of the table written
  by hand; that table keeps the entry though it is not closed, so
  closure is sufficient and not necessary. The typed
  witness is supplied. Nothing is claimed for graphs with cycles beyond
  the validity of the table. The next item says when the inferred table
  is closed.
  [Demand and the inferred table](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Phi/Forward/Demand/Defs.lean) ·
  [The inferred table is valid](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Phi/Forward/Demand/Thms.lean) ·
  [The direct diamond, inferred](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/AtomNamedDiamondRegression.lean)
- The inferred table is closed under three checked conditions, and not
  under the existing scope check and a rank alone. The demand of a block
  leaves out every register the block defines, wherever the definition
  is. A block may read a register before it defines it, or on one arm of
  a case and define it on the other, when its arrival claim lists the
  register; the existing check accepts such a claim for a block that
  nothing jumps to, since no edge has to supply it. Two small graphs of
  this kind are accepted by the existing check, ranked and saturated,
  and their inferred tables are not closed and do not keep the entry:
  the record on the edge from the entry carries the masked register. The
  conditions are these. The existing ordered-exit check accepts the
  graph with some arrival claims. Every block has a claim, and it lists
  no register that the block defines. One more round of demand changes
  no demand. The second and third are new decidable checks, and a rank
  on the labels, below the number of blocks and lowered by every jump
  from a block to a block, gives the third. Under them the inferred
  table is closed, so by the previous item the lowered and versioned
  entry reads the declared inputs only. The proof is edge by edge. Every
  demand is within the arrival claim of its block, by induction on the
  rounds. On a route of a block that passes the existing check, what the
  route needs, counting what its target is given, is within the claim of
  the block; by the condition on claims it is not defined in the block,
  so it is an input, a φ destination of the block or in its demand. In
  the normalized graph the block has a copy of everything in its demand,
  and the φ operands on each of its edges are the original operands and
  what the target is given, as the block reads them; so every route
  passes the check from the inputs, the φ destinations and the copies.
  The normalized graph is also a normalized φ graph with single
  definitions, and collapsing the exits commutes with the normalization.
  The middle step is stated for any table: the normalized graph passes
  the scope check when the entry needs inputs only and each block needs
  only inputs, its φ destinations and what it receives. On the direct
  diamond and the changed-operand variant the three conditions are
  evaluated and the closed check is not; the masked graphs fail the
  condition on claims. These are statements about scope. The check of
  the normalization and the preservation of the run hold for every graph
  with distinct labels and are not used here, and nothing here says that
  the lowered graph elaborates or is typed at given captures. The
  condition on claims is sufficient; it is not shown necessary, and it
  is not derived from the existing check for graphs in which every block
  is reached from the entry.
  [Conditions](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Phi/Forward/Closure/Defs.lean) ·
  [The inferred table is closed](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Phi/Forward/Closure/Thms.lean) ·
  [Counterexamples and the diamond](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/AtomNamedDiamondRegression.lean)
- The named elaboration succeeds under checks on the source, with no
  success assumed. For a named graph there are three: its operands are
  values or primitives applied to values, which is the fragment of the
  elaboration; its jumps go to blocks or declared exits; and its
  versioned entry reads only captures at their initial version. There is
  no condition on blocks. The versioning carries on every edge a record
  of every register that some body reads, without the parameter of the
  target, and the target unpacks all of it; so a versioned block reads
  only its own parameter, whatever the graph is, and elaborates under
  that name alone. The elaborator can fail only at an operand outside
  the fragment, an unknown label, or a read of the entry that is not a
  capture. For a φ graph the three checks come from the φ graph. The
  lowering keeps the fragment and the labels, and by the item on closed
  tables the versioned entry reads only the given registers when the
  existing check accepts the graph with every block arriving with them
  only. So the lowering of the normalized graph of a closed table
  elaborates at any captures that cover the declared inputs, at exactly
  those captures and the declared exits in their order; with the
  previous item, a ranked graph in the fragment whose claims list no
  register of their block elaborates after the inferred normalization.
  The same holds for any table that keeps the entry, closed or not. On
  the direct diamond and the changed-operand variant, with the inferred
  table and with the table written by hand, the elaboration is now a
  consequence and is not run; the lowered graphs, their typed witnesses,
  tables and ranked arrows are the ones of the earlier items. This is
  the untyped elaboration. The typed elaboration runs it and checks the
  result against the capture context, a packet type for every block and
  the exit types, and given that check it returns the same graph with
  its typing. In this item that check on the elaborated graph is a
  hypothesis, and a wrong packet type fails it though the scope checks
  hold. The later items give a typing certificate on the φ graph and
  derive the check from it, at packet types computed from the φ rows and
  the record. A φ graph with an explicit injection is outside the plain φ
  fragment. Since the elaborator learned to emit unannotated injections,
  its lowering elaborates, and only a check against an expected sum type
  can type it.
  [Source checks](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Elaborates/Defs.lean) ·
  [The elaboration succeeds](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Elaborates/Thms.lean) ·
  [Both diamonds](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/AtomNamedDiamondRegression.lean)
- A typing certificate on the φ source, and the typed packet of an
  edge. The certificate is for φ graphs in the fragment of the
  elaboration. It declares a type for every register, the inputs among
  them, and for every exit label, and it uses the existing typing of
  primitives. A binder has the type of its operand; a pattern let binds
  the components of a product and a case the sides of a sum; a jump to a
  declared exit carries a payload of the type of the exit; and on a jump
  to a block every φ row of the block takes from that predecessor an
  operand of the declared type of its destination. Declared types are
  compared by equality: nothing is inferred for a register and no
  uniqueness of types is used. The packet type of a block is computed
  from the certificate, as the product of the destination types of its φ
  rows, in order, and of the types of the registers in the record that
  the versioning carries to it, in the order of its layout; it is not a
  field of the certificate, and the typing check of the elaborated graph
  is not one either. One theorem follows a certified jump through the
  lowering and the versioning. On a jump to a block the versioned jump
  carries the packed φ operands paired with the record of the target,
  and that value has the computed packet type; the record holds source
  registers only. On a jump to a label that is not a block there is no
  record and the payload has the declared type of the label. Both are
  for any typing of the versioned names in which the current version of
  every source register has its declared type. The typed elaboration is
  not derived in this item. The statement to prove is that the
  elaborated lowering of a certified graph passes the typing check at
  the computed packet types, when the capture context has the declared
  types of the captures; the following items prove it in three parts. It
  needs three things: that the versioned bodies keep the
  current versions at their declared types, binder by binder, which the
  next item proves; that a versioned block, which takes its packet apart
  and unpacks the φ operands and the record, restores that state from
  the computed packet type; and that the elaboration to positional terms
  turns the named typing into the typing check. On the direct diamond
  and the changed-operand variant,
  with both tables, and on the graph with explicit rows, the certificate
  holds, the computed packet types are the packet types of the typed
  witnesses written by hand, and the elaborated graphs pass the typing
  check at the computed types, so the typed elaboration returns them;
  that check is evaluated there. A wrong declared type fails the
  certificate.
  [Certificate and packet types](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Phi/SourceTyping/Defs.lean) ·
  [The typed edge](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Phi/SourceTyping/Thms.lean) ·
  [Both diamonds, typed](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/AtomNamedDiamondRegression.lean)
- The versioned bodies of a certified φ graph are typed. The named typing
  of a region gives one type to every name and one to every label: a
  binder has the type of its operand, a pattern let binds the components
  of a product, a case the sides of a sum, and a jump carries a value of
  the type of its label, which is the computed packet type of a block or
  the declared type of another label. A certified body, lowered and then
  versioned from any current versions at any depth, is typed in it, for
  any typing of the versioned names that gives the declared type to the
  current version of every source register and to every later version.
  The proof is by induction over lets, pattern lets and cases, with the
  two theorems on edges at the jumps. The canonical typing, in which
  every version of a register has the declared type of the register,
  satisfies the hypothesis at every state, so type agreement needs no
  freshness of versions. A name has one type wherever it is bound, so
  binding a name again is harmless for typing; that distinct binders get
  distinct positions is a separate matter and is not used. The entry of
  the versioned lowering is the versioned entry at the initial versions,
  so it is typed in the canonical typing; this is a statement about the
  output of the versioning. The canonical typing does not type a whole
  versioned block: the block first takes its packet apart, decodes the φ
  operands and unpacks the record, and the names it binds there hold the
  rest of a tuple. The theorem is stated for any typing that is
  canonical from some depth on, so that a typing of the block can use it
  after the prefix. Two parts of the statement remained: the prefix
  of a versioned block from the computed packet type, which the next
  item proves, and the transport of the named typing to the typing check
  of the elaborated graph. The
  statement itself was probed for a missing hypothesis, with a
  capture bound again, repeated captures, the packet register as a
  capture, a φ destination that is also a capture and a binder, repeated
  block labels and row destinations, an exit label that is also a block,
  a loop that binds its φ destination again, and a read at an initial
  version in a block; its conclusion held on each, and it is unchanged.
  One of these is in the regression.
  [Named typing](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Phi/SourceTyping/Defs.lean) ·
  [The versioned bodies](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Phi/SourceTyping/Thms.lean) ·
  [Both diamonds, versioned](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/AtomNamedDiamondRegression.lean)
- A whole versioned block of a certified φ graph is typed, from its
  packet at the computed packet type. The block is the one the
  versioning produces. Its prefix takes the packet apart into the φ
  operands and the record, unpacks the record, and decodes the φ
  operands; its body is the versioned body. The typing of its names is
  explicit. The packet has the computed packet type, which is the
  product of the types of its two parts. Unpacking the record binds, for
  the register at position `i` of the layout, the register at version
  `2 i + 3` and, at version `2 i + 4`, the rest of the record; decoding
  binds, after a record of length `m`, the destination of row `j` at
  version `2 m + 2 j + 3` and the packet register at version
  `2 m + 2 j + 4` for the rest of the operands. So a version of the
  packet register has the type of what remains of the operands, an even
  version of a source register from `4` to `2 m + 2` has the type of
  what remains of the record, and every other version of a source
  register has its declared type. The temporaries do not touch what the
  body needs: after the prefix the current version of a source register
  is its initial version, an odd version from the record, or a version
  above the record from a φ row, and the body binds above all of them;
  at each of these the typing gives the declared type, so the theorem
  for bodies applies. No freshness or distinctness is assumed. The
  registers of a record need not be distinct, and the φ destinations
  need not be distinct or apart from the record or from the binders of
  the body: every binder of the prefix has its own version, and a name
  is a register with a version. The one part of the statement that
  remained is the transport from the named typing of the versioned entry
  and blocks to the typing check of the elaborated positional graph,
  which the next item proves. On
  the diamonds, with both tables and with explicit rows, every versioned
  block is typed by the theorem; a graph in which one register is a
  capture, the φ destination of a block, a register of its record and a
  binder of its body is typed in the same way.
  [Block typing](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Phi/SourceTyping/Defs.lean) ·
  [Whole blocks](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Phi/SourceTyping/Thms.lean) ·
  [Diamonds and overlapping names](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/AtomNamedDiamondRegression.lean)
- The typed elaboration of a certified φ graph is proved, and the open
  statement is replaced by a theorem. The elaborated lowering of a
  certified graph passes the typing check at the computed packet types,
  when the capture context has the declared types of the captures. The
  missing part was the transport from names to positions. A positional
  context agrees with a typing of names when every position that a name
  is sent to has the type of the name. The captures give such a context
  for the entry and the packet gives one for a block. A binder adds the
  newest slot at the type of its name and moves the older names one
  slot, so the agreement is kept under every binder, and a name that is
  bound again gets a newer slot of the same type. Under an agreement an
  elaborated value has the type of the value, an elaborated primitive is
  applied at its source type, and an elaborated body that is typed by
  name passes the positional check, when each indexed label has the type
  of the label. The index of a label is the first block with that label,
  and otherwise the first position of the label among the exits; the
  type at that index is the computed packet type of that block, or the
  declared type of the label, which is what a jump to the label carries.
  These are proved from the equations of the elaboration, and the entry
  and the blocks are then the two theorems of the previous items. The
  typed elaboration returns the elaborated graph at the computed packet
  types, and with the theorem on closed tables no elaboration is run or
  assumed: for a closed table, a graph in the fragment, a certified
  normalized graph and captures that cover the inputs at their declared
  types, the typed elaboration succeeds. Overlapping names and name
  lookup do not invalidate the statement, and no hypothesis was added:
  typing is by name, a name has one type, and the positional context
  follows the names. On the diamonds, with the inferred table and with
  explicit rows, the typing check of the elaborated graph is now a
  consequence of the certificate and is not evaluated, also at the
  packet types written by hand, which are equal to the computed ones;
  the two graphs with overlapping names are treated the same way. In
  this item the certificate is evaluated on the normalized graph; the
  next item shows that the normalization keeps it. The default
  elaborator is unchanged.
  [From names to positions](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Phi/SourceTyping/Thms.lean) ·
  [Proofs](../../../Silmaril/Proofs/SSA/Isotope/Bridge/NamedFlat/Phi/SourceTyping.lean) ·
  [Diamonds by proof](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/AtomNamedDiamondRegression.lean)
- The forwarding normalization keeps the typing certificate, for any
  table, with each copy at the declared type of its register. No
  condition is needed: not closedness, not the fragment, and no
  compatibility of forwarded operands with their destinations, so there
  is no counterexample to the plain statement. The normalization changes
  three things and reorders nothing. The reads of a body are renamed by
  the reader of its block, and each φ operand of an original row by the
  reader of its predecessor; a reader sends a register to itself or to a
  copy of it, which has the same declared type, so operands, payloads
  and φ operands keep their types, and the binders are unchanged. After
  the original rows of a block, in the order of the table, there is one
  new row for each register the block receives, with one operand for
  each listed predecessor: the register as that predecessor reads it,
  which has the type of the copy. The one fact about the graph that the
  proof uses is that the entry or block that runs a body is a listed
  predecessor of every block the body jumps to; otherwise the operand of
  a copy row would be the unit default. That holds by the definition of
  the predecessors, also when two blocks have the same label. The local
  statement is for one body and is exported. With the theorem of the
  previous item this gives the typed elaboration from checks on the
  original graph and the table: the table is closed, the graph is in the
  fragment and certified, and the captures cover the inputs at their
  declared types. With the inferred table everything is a check on the
  original graph: the scope check with arrival claims, the condition on
  claims, a rank, the fragment and the typing certificate. On the direct
  diamond and the changed-operand variant the certificate is evaluated
  on the direct graph only, for both tables, and the typed elaboration
  follows with no elaboration run or assumed. The packet types are still
  those computed on the normalized graph; nothing here relates them to
  types computed on the original graph, whose blocks receive no copies.
  [Certificate preservation](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Phi/SourceTyping/Thms.lean) ·
  [Proofs](../../../Silmaril/Proofs/SSA/Isotope/Bridge/NamedFlat/Phi/SourceTyping.lean) ·
  [Diamonds from source checks](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Composition/LetCase/Handled/Institution/AtomNamedDiamondRegression.lean)
- One semantic square goes from the original φ graph to its compiled
  program, from checks on the original graph only. On one side is the
  independent φ evaluator of the original graph, which reads every φ
  operand in the store of the predecessor, observed at the declared
  exits in their order. On the other is the typed packed program of the
  elaborated lowering of the normalized graph, run on the supplied input
  record. They are equal as trees in every model of the primitives. The
  square composes existing theorems and proves no denotation again: the
  forwarding normalization keeps the φ run; the lowering and versioning
  make it the lexical run of a named graph; the named elaboration keeps
  that run at the numbered exits; and the packed program of a typed
  elaborated graph runs as the graph does on the decoded captures. The
  last three are the steps of the existing theorem for admissions of φ
  graphs at the live-out exit interface. That theorem takes the
  elaboration and its typing as fields of an admission, and its exits
  carry a payload with a live-out record, so it does not apply to exits
  of other types and it starts from compiler output. The same steps are
  composed here at any exit types, and the elaboration and its typing
  are obtained from the source by the earlier items. With the inferred
  table the hypotheses are the scope check with arrival claims, the
  condition on claims, a rank, the fragment, the typing certificate, and
  captures that cover the inputs at their declared types; there is also
  a form for any closed table under which no block defines a register it
  receives. Typing and semantics stay apart: the certificate is used only to
  have a typing of the elaborated graph, which the typed packed program
  needs, and the steps on runs use no typing. The tree semantics is
  stated one universe above the enumerations of the atom regressions, so
  the two direct diamonds are declared again at that universe, with the
  same blocks, rows, claims, rank and types, and the square is
  instantiated on both, with the inferred table and with a table written
  by hand; nothing is evaluated on a normalized, lowered or elaborated
  graph. The square is not connected here to the ranked institution of
  the atom regressions, whose arrows are about the table read back from
  the elaborated graph; the next item relates the readback of that table
  to the packed program, and says what is still missing.
  [The source square](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Phi/SourceSemantics/Thms.lean) ·
  [Proofs](../../../Silmaril/Proofs/SSA/Isotope/Bridge/NamedFlat/Phi/SourceSemantics.lean) ·
  [Both diamonds](../../../Silmaril/Proofs/SSA/Isotope/Bridge/NamedFlat/Phi/SourceSemanticsRegression.lean)
- The checked table reified from the elaborated graph is compared with
  the typed packed program of the same graph, and the comparison is
  composed with the source square. The common observable is a weak tree
  over the events of one model, at the same decoded captures, that
  returns one value: the payload of the exit taken, injected at the
  position of that exit in the packed sum of the ordered exits. The
  readback of the table is a LetCase term of that packed type and its
  tree returns the packed value; the packed program is a region with one
  label and its tree returns the packed value at label zero. So the
  trees are equal after the exit adapter that puts the value at label
  zero, and not as written. The model is a model of the ordered
  weak-tree semantics: a typed interpretation of the primitives, an
  erased one, and their compatibility. Three statements are proved. The
  first is that native equality is sound for the tree of an erased term
  in such a model, at an environment that encodes a typed one; the
  equations treat only instructions of bottom effect as pure and the
  typed interpretation gives those as functions, and the proof is the
  existing soundness of the Kleisli denotation with the existing
  agreement of the typed denotation and the erased tree. The second is
  that the readback of the checked table of a flat graph in the fragment
  has the tree of the flat graph with the exit packed, by the readback
  theorem of the fragment and the existing tree of the flat compile. The
  third is the comparison with the packed program. Whether a witness is
  in the fragment depends on the flat graph only, and a shape check on
  the flat graph gives it; the fragment is not widened. Composed with
  the source square: under the checks on the original graph, and when
  the elaborated graph has the shape of the fragment and passes the rank
  check, there is a witness of the elaborated graph in the fragment, and
  the φ run of the original graph at the ordered exits is the tree of
  the readback of its checked table, up to the exit adapter. The shape
  and the rank check are evaluated on the elaborated graph; no theorem
  derives them from the φ graph. Both direct diamonds are instantiated,
  on the declarations of the previous item. This item gives the table a
  weak tree with the exits packed; its arrow at the ordered exits is the
  next item.
  [Shape of the fragment](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Reverse/Flat/Fragment/Defs.lean) ·
  [Readback and packed program](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Phi/SourceReadback/Thms.lean) ·
  [Both diamonds](../../../Silmaril/Proofs/SSA/Isotope/Bridge/NamedFlat/Phi/SourceSemanticsRegression.lean)
- The arrow of the checked table is related to the weak trees of the
  previous item, in the existing weak-tree Kleisli model. The native law
  of a checked table equates its arrow with the categorical denotation
  of its readback, between a context map and the unpacking of the packed
  sum into the ordered exits, in any strong Elgot Freyd category with a
  central unit and coherent region typing. The Kleisli category of the
  tree monad is one: a model of the ordered weak-tree semantics gives
  coherent region typing by its compatibility, and the unit of a Kleisli
  category of a strong monad is central. So the law is instantiated as
  stated, at any signature over sorts with carriers one universe above
  the replies of the events; no semantic definition is added. One link
  was missing. The categorical denotation of a LetCase term was related
  to the direct monadic one at another presentation of the structural
  type model. The two presentations are proved equal: they differ in
  the witness that the empty type is initial, which is unique. With
  that, the categorical denotation of a LetCase term in this model
  returns the weak tree of the erased term, by the existing agreements.
  The common observable is a weak tree at the ordered exits that returns
  the position of the exit taken and its encoded payload. Unpacking a
  value of the packed sum and packing the exit at label zero returns the
  encoded value, and packing is injective on exits. So the arrow of a
  checked table with each exit packed is the tree of its readback at
  label zero, and when the readback returns the packing of an ordered
  tree the arrow has that tree. For the checked table of a flat graph in
  the fragment, at the supplied record as a point of the captured
  context: the arrow has the tree of the flat graph at the ordered
  exits, and with each exit packed it has the tree of the typed packed
  program. Composed with the source: under the hypotheses of the
  previous item, the φ run of the original graph with its exit numbered
  in the ordered exits agrees with `denoteRanked` of the checked table
  of the elaborated graph at its original entry zero. Both direct diamonds
  use the same coherent weak-tree Kleisli interpretation. The public
  `CoherentRegionInterpretation` and `RankedEntry` accept independent sort
  and instruction universes. `denoteRanked` also accepts independent object
  and morphism universes. `CoherentRegionModel` indexes that interpretation
  by a primitive signature.

  `rankedInst` and `rankedInstitution` use `TypeSignature.WithUniverses`
  and `InstrSig.WithUniverses`, with independent sort, instruction, and
  effect levels. The existing `TypeSignature` and `InstrSig` names denote
  their small and same-level specializations, respectively. A signature
  map preserving the type formers translates both checked entries and
  pulls back every coherent target model. Region witness transport gives
  the same native arrows under transport of the endpoints. The corridor
  preserves and reflects equality of those arrows, and the sentence and
  model actions preserve identities and composition. The weak-tree
  regression uses actual visible events and a signature map changing
  atomic sorts, instruction names, and effects. Its two checked entries
  retain distinct positions in the same ordered exit list.

  The native `finiteExitInst` uses the same coherent model category and
  signature reduct at these levels. `rankedFiniteExitCorridor` lowers both
  checked entries at the original ordered interface. `sat_rankedFiniteExit`
  gives the satisfaction biconditional for each such lowering in the same
  model. `rankedFiniteExitNatural` commutes with the full type-former-preserving
  signature action on sentences and models. The weak-tree regression checks
  this square and satisfaction in its concrete target model and reduct.

  The exact image of `rankedFiniteExit` consists of equations whose two
  native sides are literal `Program.toFiniteExit` renderings of the captured
  packet grammar. Numbering these witnesses gives checked ranked entries,
  and type-former-preserving signature maps preserve membership in the
  image. Every ranked lowering begins with a join, so a direct branch
  equation rules out a section of the exact sentence map even at one
  signature with an available sort.

  `readbackFiniteExit` gives checked ranked entries for every admitted
  `FiniteExitEquation`. Each finite-exit side has an outward label. The
  compiler evaluates its packed result once and dispatches that result to
  the original ordered exits. The reverse corridor preserves each native
  arrow and gives a satisfaction biconditional in every coherent model with
  central unit. Its signature square commutes at both native arrows in
  every coherent target model, including the visible weak-tree regression
  for direct branches outside the exact image. Strict commutation of the
  numbered tables with signature change remains open. This readback
  concerns the structured `FiniteExit` datatype. Reflection of arbitrary
  target typing and completeness for general CFGs remain open here. The
  exact SSA packing comparison (`encodeFiniteExitNatural`), validated
  LetCase and grammar comparisons still use the small specialization.

  `rankedFiniteExitSemanticNaturalIso` gives inverse natural corridors
  between the ranked and native finite-exit semantic institutions,
  including at weak-tree universes. The existing `semSetoid` identifies
  sentences when they agree on satisfaction in every coherent model at
  their signature. This relation concerns truth of equations and permits
  different interfaces. A signature map preserves it by evaluating in
  each target model's coherent reduct. With central unit, both round
  trips preserve the individual arrows and therefore give inverse maps
  on classes. The direct branch obstruction still rules out a section
  on exact sentences. These are model-relative sentence quotients and
  give no completeness theorem for a rewrite system.
  [Weak-tree arrow of a table](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Categorical/WeakTree/Thms.lean) ·
  [From the φ source to the arrow](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/Phi/SourceCategorical/Thms.lean) ·
  [Both diamonds](../../../Silmaril/Proofs/SSA/Isotope/Bridge/NamedFlat/Phi/SourceSemanticsRegression.lean) ·
  [Exact image and native readback](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Institution/Readback/Thms.lean) ·
  [Semantic quotient comparison](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Institution/Semantic/FiniteExit/Thms.lean) ·
  [Ranked weak-tree institution regression](../../../Silmaril/Proofs/SSA/Isotope/Bridge/Acyclic/Positional/Capture/Institution/WeakTreeRegression.lean)
- At fixed source syntax, value context, and exits, lifting all target
  denotation witnesses up to equality of transported arrows is equivalent
  to reflection of region typing. Once the source judgement is typable,
  forward transport and target coherence give the arrow equality. A
  type-former-preserving reverse signature map that is a left inverse on
  types and primitives suffices for reflection. A collapsing type map
  makes a branch between distinct source types well-typed at the target.
  Even for a split map, a target typing can choose an unused local
  parameter outside the image. Reflection recovers the judgement, and
  that particular local layout has no preimage.
  [Witness lifting criterion](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Institution/Pullback/Witness/Lift/Thms.lean) ·
  [Split and collapsing probes](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Examples/TypeChange/Thms.lean)
- In a distributive Freyd interpretation with central unit, binding a term
  and returning the newest variable satisfies let-η. The exact LetCase room
  also contains a Boolean operation algebra that rejects the closed unit
  instance, so unrestricted entailment reflection fails. Separately,
  ordinary total functions cannot interpret unrestricted coproduct iteration:
  a loop that always takes the recursive arm would give a function from the
  unit type to the empty type. The branch/join calculation compares a
  shared block applying a primitive to the passed payload with copies of
  that block in the two arms. It uses the transported-diagonal centrality
  condition from the case/continuation law, and the same equality holds
  for the actual SSA regions in the coherent expansion.
  [Let-η obstruction](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Institution/Expansion/Laws/Thms.lean) ·
  [Branch/join satisfaction](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Institution/Expansion/BranchJoin/Thms.lean) ·
  [Checked examples](../../../Silmaril/SSA/Isotope/Bridge/Acyclic/Examples/Expansion/Thms.lean)
- The existing [λSSA observational institution](../../../Silmaril/Raw/SSA/Isotope/Institution/Observational/Calculi.lean#L160)
  uses scoped operational sentences over discrete scope signatures.
  Soundness of the full exact equational presentation remains separate.

## Guarded iteration and resumptions

CALCO 2019 article 13, Definition 19, identifies ordinary Elgot monads with the
totally guarded special case. LetIter and the λSSA CFG dispatcher use an
iteration operation on every arrow `X ⟶ Y ⨿ X`, and their Freyd interface
requires uniformity against mapped value arrows and strength for the carried
context. A guarded-only model would need proofs of guardedness for each
lowered loop, including silent back edges. The paper's Corollary 26 provides
guarded iteration on a coinductive resumption monad, and Theorem 28 gives its
free-extension property under the stated existence assumption.

`Silmaril.SSA.Isotope.Calco2019.Resumption.Thms` connects the λSSA
instruction-resumption machine to that guarded iteration. The next control
and external state lie under a suspension after each successful instruction.
The initial observation factors through the left coproduct injection, so the
body is guarded even under the least guard on observations. For deterministic
instruction models and a chosen final coalgebra with the stated suspension
and head-reading operations, `Machine.room_return_iff` preserves and reflects
the existing room's finite returns at every exit. Faults, divergence,
scheduling, and the free-extension property are separate claims.
[Levy and Goncharov, *Coinductive Resumption Monads: Guarded Iterative and Guarded Elgot*](https://doi.org/10.4230/LIPIcs.CALCO.2019.13)

## Status

| Item | Status |
| --- | --- |
| Acyclic λRTL: syntax, both semantics, frame, agreement under `NoClobber` and on SSA, counterexample | proved |
| Institutions `ssa`, `rtlObs`, `rtlFull`, comorphism `ssaToRTL`, logic graph `hets` | proved (functoriality, satisfaction conditions) |
| λRTL/λSSA with a self-recursive `where` over lawful Elgot monads, loop institutions, `loopSSAToRTL`, `acyclicToLoopSSA` | proved |
| Versioning λRTL → λSSA, soundness, `versionCoHom` | proved; assumes pair-lawful models (a hypothesis of the theorems, not an axiom) |
| de Bruijn and locally nameless presentations, round trips, α-equivalence, comorphisms, inverse pair modulo semantic equivalence | proved; infinitude enters only through `Supply V` |
| Flat CFG, `flatten`, validator soundness | proved for acyclic CFGs; the validator is syntactic (flattenings up to relabelling) |
| λRTL over `Lir` operators, `absDiff` example | proved (`decide` / kernel evaluation, no `native_decide`) |
| `toLambdaSSA` exact for finite outcomes; `ofLambdaSSA` correct on `RootFits` | proved (Raw development and `Proofs`), under the stated call-oracle and frame hypotheses |
| Let-family and λSSA Raw developments, Elgot instances, behaviour refinement | proved (Raw: valid, unrefined) |
| Let-family equational, refinement and observational institutions; borrowing; `syntacticModelIsInitial`; `iterSSAIso` | proved (Raw) |
| Thesis λiter/λcase initiality in `Alg S`, equational completeness | proved (Raw port); initiality among algebras of the presentation, not among Freyd or Elgot categories |
| Thesis λiter initiality into strong Elgot Freyd models | proved (Raw port), assuming the coherence classes `TypingCoherent` and `LawfulModel` (hypotheses) |
| Instances of `TypingCoherent` and `LawfulModel` for the Kleisli category of a lawful Elgot monad; initiality into the Kleisli model, and at `Part` | proved (Raw port) |
| Quantitative refinement calculus: initiality among algebraic and ordered models, completeness, categorical interpretation | proved (Raw); initiality among algebras of the presentation, not among Freyd/Elgot categories |
| Proof-relevant LetIter typed equations in the associated Kleisli model | proved under a lawful Elgot monad and the typed instruction model |
| Exact LetIter equations translated to thesis categorical models | proved under signature compatibility, typing coherence and lawful model hypotheses |
| Exactly typed λSSA expressions and nested CFG regions have structural categorical denotations | proved, with uniqueness under the corresponding coherence class |
| Quantitative categorical soundness and initiality | proved for letseq, letcase and letiter over the fixed signature |
| Quantitative categorical completeness | proved for singleton-input refinement and equations |
| Bridge: typing, axioms, equivalence, completeness agreement | proved under `TypeCompat`, `InstrCompat`, `EffCompat` |
| A translation of models between the Isotope equational models and `Alg S`; equivalence of the model categories; bridges for let-seq and let-case | open |
| The paper's "syntax is the initial distributive Elgot category" | open |
| Mutually recursive `where` | open |
| Syntactic round trip λSSA → λRTL → λSSA up to α; an equivalence of the SSA subinstitutions | open: erasing version tags is not a left inverse; register-renaming invariance is proved for global injective renamings only |
| Typing (first-order types, effects) on λRTL and typed sentences | open |
| Categorical (distributive Freyd–Elgot) models for λRTL; categorical initiality for λseq, λcase, acyclic λSSA, λSSA, λRTL | open |
| Lowering of the word fragment (straight-line code, one conditional) to `Lir` with exact simulation against the C-backend small-step machine | proved; hypotheses: the frame agrees with the store on the free registers, the block is entered at index 0 with an empty call stack, the `case` payload binders are dead |
| Lowering whole flat CFGs to `Lir.Func` (several conditionals, `join`, `let2`, sums, `abort`, several exits, loops, calls, memory) with a validator, for translation validation | open |

There is no `sorry`, no `axiom` declaration, no `native_decide` and no `Task`
declaration in this project. Every constant in its modules depends only on
`propext`, `Classical.choice` and `Quot.sound`.

## Building

```sh
lake build --wfail Silmaril.SSA.LambdaRTL.Thms Silmaril.SSA.LambdaRTL.CFG.Thms \
  Silmaril.Machine.LambdaRTLLir.Thms Silmaril.Machine.OfLambdaSSA.Thms \
  Silmaril.SSA.Isotope.Thms Silmaril.SSA.Isotope.Institution.Thms \
  Silmaril.SSA.Isotope.Bridge.Categorical.Thms Silmaril.SSA.Thesis.Categorical.Thms \
  Silmaril.SSA.Isotope.LetIter.Thms Silmaril.SSA.Isotope.LambdaSSA.Categorical.Thms \
  Silmaril.SSA.Isotope.LambdaSSA.Kleisli.Thms \
  Silmaril.SSA.Thesis.Kleisli.Thms Silmaril.SSA.Isotope.Refinement.Thms \
  Silmaril.SSA.Isotope.Bridge.Acyclic.Examples.Thms \
  Silmaril.SSA.Isotope.Bridge.Acyclic.Categorical.Realization.Thms \
  Silmaril.SSA.Isotope.Bridge.Acyclic.Institution.Functor.Thms \
  Silmaril.SSA.Isotope.Bridge.Acyclic.Institution.TypeChange.Comparison.Thms \
  Silmaril.SSA.Isotope.Bridge.Acyclic.Examples.TypeChange.Thms
```

The root target `lake build --wfail Silmaril` builds all of them.

## Layout notes

- The Raw trees (`Silmaril.Raw.SSA.Isotope`, `Silmaril.Raw.Machine.RTL`,
  `Silmaril.Raw.Semantics.{Behaviour,Categories}`) are valid but unrefined proofs
  behind thin headers. They are not an API; use the headers.
- The RTL closure's `Lir` syntax and little-endian words, and the behaviour layer's
  traces and refinement, re-export `Silmaril.Machine.CBackend.Lir.Syntax.Defs`,
  `Silmaril.Machine.LittleEndian`, `Silmaril.Machine.Trace` and
  `Silmaril.Machine.CBackend.Behaviour.Refinement.Defs`: the copies declared the same
  names. The C-backend modules are those of the Cerberus wave, copied unchanged.
- `Silmaril.Semantics.Behaviour` and its Raw tree import
  `Silmaril.Machine.Behaviour.{Outcome,Semantics}`, an exception to the region map
  (`Semantics` does not list `Machine`). Moving them under `Machine` is a
  follow-up.
- Several Raw modules use `Silmaril.Foundations.InfiniteTrace`, which is not a
  region, like the existing x86 and process modules.
- `Silmaril/Raw/SSA/Isotope/Logic/Metatheory/Theory/` extends the public
  `Silmaril.Logic.Metatheory` theory-model API (reindexing, ordered models,
  generated congruences) for the let-family institutions; it declares into that
  namespace but adds no clashing names. Its promotion into `Logic` is a follow-up.
- The Raw modules that no header imported are imported by
  `Silmaril.SSA.Isotope.Institution.Thms` and `Silmaril.SSA.Thesis.Categorical.Thms`,
  so the root build checks them.
- The flowgraph-to-λSSA translation of the Cambridge optimising-compilers
  exercises is not included: it depends on an exercise course, and library
  regions do not import courses.

## Sources

- Ghalayini and Krishnaswami, *The Denotational Semantics of SSA* (2024), arXiv
  preprint: three-address code and dominator trees (§2.1), λSSA syntax (§3), the
  equational theory (§4) and distributive Freyd–Elgot semantics (§5).
- Ghalayini, *Categorical Imperative Programming* (PhD thesis), and its
  formalisation, [imbrem/thesis](https://github.com/imbrem/thesis) at
  `69a8126f2d3eb6d32050e0bd9511251b33dbcea7` (CC0-1.0). `Silmaril/Raw/SSA/Thesis/`
  (71 modules) is a port of its λiter and λcase formalisation; the module map and the
  licence are in [`NOTICES/imbrem-thesis`](../../../NOTICES/imbrem-thesis/README.md).
  The Elgot interfaces follow
  its Freyd–Elgot and monad-transformer chapters by content; the CFG flattening's
  structural block addresses are modelled on
  `formalization/thesis/Isotope/TAC/Bridge/DomFlat.lean`, with a new construction;
  the Raw let-family `RawTheory` modules follow its locally nameless presentation.
  None of those modules is a copy of thesis code.

Apart from the thesis port (CC0), the code in this project originates in Silmaril
and is released under the repository's MIT licence. No other third-party code, no
fixtures and no binaries are included.
