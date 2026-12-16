# Transporting typed Hoare judgments

Use `Silmaril.Logic.Hoare.Transport.Thms` to compose correctness guarantees
over the [typed Hoare interface](typed-hoare.md). The namespace is
`Silmaril.Logic.Hoare.Transport`. This is a new Silmaril development.
[Neel Krishnaswami](../../NOTICES/KrishnaswamiSSA/README.md) wrote the SSA
calculus, nominal machine and concurrent separation logic that motivate the
frame and progress conditions.

## Which way does a proof travel?

Let `S` specify a program and `T` implement it. A
[`Translation S T`](../../Silmaril/Logic/Hoare/Transport/Defs.lean)
maps both type indices, code, preconditions and input-dependent postconditions
forwards. The assertion maps preserve entailment. For concrete states the
projection goes **backwards**. A concrete state satisfies the translated
predicate when its projection satisfies the original one.

A `Refinement S T` transports validity of both partial and total triples.
Use `f.mapPartial h`, `f.mapTotal h` or `(f.comp g).mapTotal h`.
`Translation.refine` separates preservation of safety from the obligation to
prove target progress on source total triples. It makes no claim about
transporting derivations. `Exact f` additionally reflects each judgment.

The [transformer rules](../../Silmaril/Logic/Hoare/Transport/Rules.lean)
explain how to construct and use these arrows.

* `partial_conseq` and `total_conseq` strengthen the translated precondition
  and weaken the translated postcondition when the target has the relevant
  weakest precondition and permits postcondition weakening.
* With representable weakest preconditions, preservation for **every**
  precondition is equivalent to
  `f.pre (wp S c q) ≤ wp T (f.code c) (f.post q)` for total correctness.
  The partial rule uses `wlp`. Use `Translation.ofWP` to combine the two.
* For [inverse image](../../Silmaril/Logic/Hoare/Transport/Pullback.lean)
  along `π`, `total_pullback_iff` identifies exactness at fixed code and
  postcondition with the source WP being `Set.kernImage π` of the target WP.
  This tests **all** concrete states above each abstract state, including
  empty fibers. `partial_pullback_iff` gives the liberal version.

## How to discharge the obligations

When introducing syntax interpreted by lowering into an existing logic,
use [`reindex`](../../Silmaril/Logic/Hoare/Transport/Reindex.lean).
It inherits WLP and WP when available. `lowering_exact` gives reflection
for that interpretation. Alternatively, `Translation.pullProofs` defines
a source proof system by using target derivations as certificates.
`Exact.sound` transfers soundness to this system under reflection.

For maximal operational runs, [`ofRuns`](../../Silmaril/Logic/Hoare/Transport/Runs.lean)
checks concrete entry existence whenever the specification has an entry,
reflection of reachable undefined behavior, and coverage of each concrete
run by the specification's completed observations. The common view keeps
projected returns and traps. A single nonreturn tag covers blocking, stuck
runs and divergence. This suffices for the two judgments, which ignore the
trace. Matching finite returns alone cannot establish total correctness.

For [separation assertions](../../Silmaril/Logic/Hoare/Transport/Separation.lean),
`preservesSep_iff` requires mapping joins and lifting every split of the
projection of a **given whole**. `preservesWand_iff` requires mapping joins
and lifting every extension of a **given part**. Both properties compose.
`assertion_preimage` also checks atoms and the exact preimage of the unit.
`PreservesSep.framed` transfers an already framed contract. A frame rule
for the underlying program still requires a semantic argument.

## An institution of implementations

[Systems](../../Silmaril/Logic/Hoare/Transport/Category.lean) bundle a program
family and logic. Their arrows are refinements. Exact arrows form Mathlib's
`WideSubcategory exactArrows`.

In the [institution](../../Silmaril/Logic/Hoare/Transport/Institution.lean),
a signature is a system `S`, a sentence is a typed triple with its mode,
and a model is an implementation `h : S ⟶ M`. Model morphisms are
commuting triangles in `Under S`. The reduct of `h` along `f : R ⟶ S`
is `f ≫ h`. Satisfaction in the reduced model and satisfaction of the
translated sentence in `h` test the same triple in `M`.

`institution` is the functor into rooms. Use `bundled` for the
single-universe `Inst` and `(corridor f).entails_map` for semantic
consequence. `model_map` proves preservation along model morphisms.
`valid_iff_all` tests validity using the identity implementation.
Comparing the base logics directly gives an iff for all sentences
precisely for exact arrows (`exact_iff_base`).

## A composable typed example

Store extra metadata beside the value and keep it unchanged during execution.
The forward guarantee works for any metadata type. To reflect judgments,
the proof below supplies a value so every source state has a representative.

```lean
import Silmaril.Logic.Hoare.Transport.Thms

open Silmaril.Logic.Hoare.Typed Silmaril.Logic.Hoare.Transport CategoryTheory

namespace Client

-- An extra register can hold metadata of arbitrary type. The user
-- function reads and returns a value in the specified finite range.
abbrev programs (K : Type) :=
  Program.of (fun n m : Nat => (Fin n × K) → (Fin m × K))

abbrev model (K : Type) : Pointwise (programs K) where
  State n := Fin n × K
  Post _ m := Set (Fin m × K)
  valid c q x := c x ∈ q
  ends _ _ := True

def extend (K D : Type) : Refinement (model K).logic (model (K × D)).logic where
  input n := n
  output m := m
  code f x := let y := f (x.1, x.2.1); (y.1, y.2, x.2.2)
  pre p := (fun x => (x.1, x.2.1)) ⁻¹' p
  post q := (fun x => (x.1, x.2.1)) ⁻¹' q
  pre_mono := fun h => Set.preimage_mono h
  post_mono := fun h => Set.preimage_mono h
  mapPartial h _ hx := h _ hx
  mapTotal h := ⟨fun _ hx => h.1 _ hx, fun _ _ => trivial⟩

theorem extend_exact (K D : Type) (d : D) : Exact (extend K D) where
  reflectPartial h x hx := h (x.1, x.2, d) hx
  reflectTotal h := ⟨fun x hx => h.1 (x.1, x.2, d) hx, fun _ _ => trivial⟩

example : Exact ((extend Unit Bool).comp (extend (Unit × Bool) Nat)) :=
  (extend_exact Unit Bool false).comp (extend_exact (Unit × Bool) Nat 0)

-- An empty metadata type gives no concrete entries above a source input.
example : ¬ Exact (extend Unit Empty) := by
  intro hf
  let c : (programs Unit).Code 1 1 := id
  let p : Set (Fin 1 × Unit) := Set.univ
  let q : Set (Fin 1 × Unit) := ∅
  have bad : PartialCorrectness (model Unit).logic p c q :=
    hf.reflectPartial (fun s _ => s.2.2.elim)
  exact bad (0, ()) (Set.mem_univ _)

example {A B C : System} (f : A ⟶ B) (g : B ⟶ C) (s : Sentence A) :
    (room B).Sat (Under.mk g) (s.map f) ↔ (room A).Sat (Under.mk (f ≫ g)) s :=
  satisfaction f (Under.mk g) s

end Client
```

## SSA frontends, frames and schedules

The examples below use [Neel Krishnaswami's original SSA revision](../../NOTICES/KrishnaswamiSSA/README.md#original-import)
`80df7eaef18731316a51ccf036a32b6eb662b033`. The typed transports and their
proofs are Silmaril extensions. Import `Silmaril.SSA.HoareTransport.Thms`
and use the namespace `Silmaril.SSA.HoareTransport`.

### Lowering

The [frontend arrows](../../Silmaril/SSA/HoareTransport/Frontends.lean)
`lowerSequential` and `lowerConcurrent` are exact because the shared
`TypedHoare` logics use the lowered region at each input environment.
`ordinaryToLexical` uses an explicit dominance derivation.
`ordinary_comp` identifies the two-stage translation with direct lowering.

### Changing the scheduler

The [pool model](../../Silmaril/SSA/HoareTransport/Coverage.lean)
keeps exits, faults, deadlocks and divergence. `total_iff` requires a
nonempty observation set and a framed exit for **every** observation, at
every compatible whole state. Exit witnesses respect bound private names.
For a code or scheduler change, `ofCoverage` checks inclusion of concrete
observations in the abstract ones and concrete nonemptiness whenever an
abstract return is possible.

The [scheduler comparison](../../Silmaril/SSA/HoareTransport/Scheduling.lean)
uses the two existing deadline policies. `fair_nonempty` extends the empty
history to a finite stop or a strongly fair path. A reachable thread at
bottom counts as divergence too. For an equivariant machine, the unrestricted
judgments coincide with the machine triples on `run σ`. Fairness can
remove divergent runs. It preserves finite exits, faults and deadlocks.

### Typed concurrent programs

[`FairFrontend`](../../Silmaril/SSA/HoareTransport/FairFrontend.lean)
keeps the input environment, the postcondition and the initial pool of
`TypedHoare.Concurrent`. `lower_restrict` proves that lowering and changing
scheduler commute. With base machine equivariance the
[typed results](../../Silmaril/SSA/HoareTransport/Thms.lean) give the
following guarantees.

| Result | Guarantee |
|---|---|
| `wlp_eq`, `wp_chain` | WLP is unchanged. Unrestricted WP entails weakly fair WP, which entails strongly fair WP. |
| `total_unrestricted_iff` | Given fair total correctness, unrestricted total correctness holds exactly when raw divergence is impossible on every admitted input and frame. |
| `partial_frame`, `total_frame` | Frame a fair judgment given finite supports of the postcondition and added frame at each environment. Regrouping owned parts preserves the whole state seen by the scheduler. |
| `close_wlp`, `close_wp` | Initializing the open CSL weakest assertion suffices for the fair judgment. These results require an inhabited formula type and the support law W1. Total correctness additionally requires `Concurrent.Discharged`. |

The open CSL consequences are one-way. At an immediate exit,
[`TypedHoare.Open.no_post_independent_must`](../../Silmaril/SSA/TypedHoare/Open/Thms.lean)
rules out expressing open total validity as open partial validity
conjoined with a postcondition-independent progress test. Open total
validity also constrains the obligations recorded at the exit. Our
`HoareLogic` models concern the scheduled program. These arrows do not
identify arbitrary schedulers, memory models or revisions of the calculus.

### Lowering, deadlock and model reduction

The first example changes code and scheduler. The second uses the
[two-lock theorem](../../Silmaril/SSA/HoareTransport/Locks.lean).
Both acquisition orders preserve the owned resource on return, and both
can return. Only matching orders guarantee termination without deadlock.
The proof of `locks_contract` transports the positive judgments through
`toFair` and `weakToStrong` and tests the negative one on the empty frame.
The last example uses a fair implementation as an institutional model.

```lean
import Silmaril.Logic.Hoare.Transport.Institution
import Silmaril.SSA.HoareTransport.Thms

open SSA SSA.Ref
open Silmaril.Logic.Hoare.Typed Silmaril.SSA.TypedHoare Silmaril.SSA.HoareTransport

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {W : Type} [NomSepAlg A W]
  {I : Ref.Model A S W} (T : ThrModel I) {Γ K : Ctx S} {B : Ord.Iface S Γ K}
  {keep : Ord.Lab B.N → Prop} {par : B.KLab keep → Option (B.KLab keep)}
  (d : B.Der keep par Γ B.inpName K B.exitName none)

-- Lower an ordinary SSA graph in two stages, then restrict schedules twice.
example (he : I.mach.Equivariant) (g : Ord.Prog B)
    (p : Set (I.env Γ × W)) (q : I.env Γ → Set (I.lab (lty K) × W))
    (h : Plain.TotalCorrectness (Concurrent.logic (Frontend.ordinary (Concurrent.embed T) d))
      p g q) :
    TotalCorrectness (FairFrontend.logic (Concurrent.refined T) .strong)
      p ((d.reg g).tr.emb T) q := by
  let lower := (ordinaryToLexical T d).comp (lowerConcurrent (Concurrent.lexical T))
  let fair := (FairFrontend.restrict (Concurrent.refined T) .weak he).comp
    (FairFrontend.strengthen (Concurrent.refined T))
  exact (lower.comp fair).mapTotal h

-- One concrete program, independent of the choice of base instruction set.
open SSA.DeadlockOutcomes in
example (he : I.mach.Equivariant) (h : W) :
    ¬ Plain.TotalCorrectness (scheduled I.Mt PUnit .strong) ({h} : Set W)
      (St.init (Locks.program true)) ({(PUnit.unit, h)} : Set (PUnit × W)) :=
  fun ht => Bool.noConfusion ((locks_contract (I.mt_equivariant he) h true).2.mp ht)

-- A fair implementation of refined SSA is a model. Reduct along
-- frontend lowering composes the two translations.
open Silmaril.Logic.Hoare.Transport CategoryTheory in
example (F : Frontend (Concurrent.Region T)) (he : I.mach.Equivariant) :
    let B := System.of (Concurrent.logic F)
    let L := System.of (Concurrent.logic (Concurrent.refined T))
    let M := System.of (FairFrontend.logic (Concurrent.refined T) .strong)
    let f : B ⟶ L := lowerConcurrent F
    let h : L ⟶ M := FairFrontend.restrict (Concurrent.refined T) .strong he
    ∀ s : Sentence B, (room L).Sat (Under.mk h) (s.map f) ↔
      (room B).Sat (Under.mk (f ≫ h)) s :=
  fun _ => satisfaction _ _ _
```

### Release/acquire memory

The optional [`Silmaril.SSA.HoareTransport.ReleaseAcquire`](../../Silmaril/SSA/HoareTransport/ReleaseAcquire.lean)
import connects the [per-triple visibility test](../../Silmaril/SSA/TypedHoare/ReleaseAcquire/Thms.lean)
to transport of a whole frontend. For each program take its unrestricted
WLP at postcondition true. `CertifiedFrontend.Compatible F` tests the
existing pool certificate at each such input and every admissible initial
memory, root and frame.

`compatible_iff` proves this condition necessary and sufficient for
preserving all partial judgments with code and assertions unchanged.
`transfer` gives a composable refinement that also preserves total
judgments. The proof can weaken to true because it has empty support.
It needs no general postcondition weakening rule. `lower_exact` applies
within release/acquire, and `lower_transfer` gives the commuting square
when the native language passes the compatibility test. No universal
visibility hypothesis is installed as an instance.

### Fork and join

Import [`Silmaril.SSA.HoareTransport.Examples`](../../Silmaril/SSA/HoareTransport/Examples.lean)
for an end-to-end application to [Krishnaswami's program](../../Silmaril/SSA/Krishnaswami/Std/Example/Defs.lean).
The parent allocates a cell, gives it to the child, joins, reads the
updated value, frees the cell and returns 1. `fork_join_strong` applies
both scheduler refinements to the contract derived in
[`TypedHoare.Examples`](../../Silmaril/SSA/TypedHoare/Examples.lean).
Starting with no owned cells and any outside heap, `fork_join_observations`
proves that at least one observation exists and all are framed exits
satisfying that contract.

## Reproduce

Save the two Lean blocks as `Client.lean` and `SSAClient.lean` and run
from the repository root.

```sh
make check CHECK_TARGETS="+Silmaril.Logic.Hoare.Transport.Thms +Silmaril.SSA.HoareTransport.Examples"
lake env lean -DwarningAsError=true Client.lean
lake env lean -DwarningAsError=true SSAClient.lean
lake env leanchecker --fresh Silmaril.Logic.Hoare.Transport.Thms
lake env leanchecker --fresh Silmaril.SSA.HoareTransport.Examples
```

For individual dependency checks, add `#print axioms locks_contract` or
`#print axioms FairFrontend.total_frame` to the second block.
