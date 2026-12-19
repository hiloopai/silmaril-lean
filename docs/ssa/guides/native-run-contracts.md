# Native contracts for concurrent SSA

**[Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md)** wrote
*SSA-v2*, including its safety relations, run effects, equalities and
soundness proofs. This guide uses the [current model](../ssa-v2/current-model.md)
through [`7f394f5c`](../ssa-v2/krishnaswami-7f394f5c.md).
The contract translation, local coverage criterion and tests here are
independent Silmaril additions.

Use [`Silmaril.SSA.NativeRunContracts.Thms`][thms] for SC and abstract
safety, or [`Silmaril.SSA.NativeRunContracts.RA`][ra] for both SC and RA.
The namespace is `SSA.NativeRunContracts`. Neither import replaces the
[earlier concurrent adapter](ssa-institution-adapters.md).

For a concrete program, see [two dynamic workers on Sail and RAV](sail-rav-lifetimes.md).
It applies native safety to the erased program and matches allocation, transfer and
retirement against checked Sail calls.

## Choose the contract

The carrier is [`SSA.Vff77e904.Ref.CJudg`][judg]. The current SC predicates
are in [`SSA.V933cfb5a.Ref.CJudg`][sc]. For each judgment `j`, the translation
builds **one** [native triple][defs]. Its resource is the calculus part
including the obligation token. Its code is the original term or pair of
terms. `c.Valid` abbreviates `Native.Valid c.meaning (Native.contract c.pre
c.term c.post)`, consequence from no premises at the identity link.

| Source claim | Contract | Equivalence |
| --- | --- | --- |
| `Safe j` | `safeContract (sc T) j` | `safe_iff` |
| `Valid j` | `validContract (sc T) j` | `valid_iff` |
| `Sem E j` | `semContract (sc T) E j` | `sem_iff` |

Each equivalence has native validity on the left. Use `.1` to recover the
source claim and `.2` to interpret it. No derivation, valid specifications
or standard heap are required for these SC equivalences.

- **Safety** uses [`SafeRel.ValidAt`][safety]. At each input, check every
  holding whose erasure satisfies the precondition and every larger name set
  at which the holding is known. Regions reserve the environment's support.
  Labels also reserve the incoming value's support. Partial mode uses
  `scRuns`. Total mode uses [guarded hereditary totality][total], with all
  levels and obligations allowed by the input token.
- **Effects** use [`V4b3f8f5b.SC.EffAtR`][effects]. For each promised tag
  and admitted part, `Pool.ValidRuns` checks the exit tag with the empty
  stop post. `V4b3f8f5b.SC.Pool.UnitR` checks the corresponding run
  predicate. A region promises `F.fx ε`. A label promises `K.fx e` for
  its actual incoming value `e`. The resource post belongs to safety.
- **Equations** have no effect premise. `Safe` and `Valid` check both
  terms in partial mode. `Sem` uses `E b` at the equation's own flag
  `b`, via the existing [region and label equivalences][eq]. The run
  post hides the final lockset and requires the names of the returned
  part to be known. `valid_of_sem` forgets the equality under SC.

The [component equivalences][readings] also work independently.
`safeIn_iff` handles arbitrary moded safety structures.
`safety_effects_iff` factors validity for any family of safety relations.
`validIn_iff` uses the conjunction `j.SafeIn σ ∧ j.Eff`.
`semIn_iff` accepts the lifted specifications required by the source.

## Change the holdings

Fix an initial reservation `s`, a precondition `p`, a map `f` into the
original holdings and a knowledge test `K` on its domain.
[`KnownImage`][defs] means that for each `D ⊇ s` and each holding `ρ`
whose erasure is in `p`, the following are equivalent.

1. The original relation knows `ρ` at `D`.
2. Some `y` satisfies `K D y` and `f y = ρ`.

[`comap_contract_iff`][holdings] uses this condition separately at each
input. It allows arbitrary code and needs neither a global section nor
monotone knowledge. `knownImage_of_sect` accepts the source's stronger
section. `knownImage_iff` proves necessity **uniformly over all safety
tests on reservations and holdings**. For a fixed machine coverage is
sufficient. Distinct holdings can have identical erasures and different
safety results.

## What transfers to RA?

Given `R : SSA.RAV.Over I.Mt Mem`, [`ra_safety_eq`][ra] identifies the
two safety interpretations at arbitrary inputs, code and predicates.
`ra_entails_iff` consequently works with any native link, any set of
premises and any sentence when run effects are shared. `ra_safe_eq`,
`ra_valid_eq` and `ra_sem_eq` identify the translated triples themselves.

For the source's moded RA structure also supply
`∀ f, (Sg.sp f).Valid (Sg.fresh f)`. Then `ra_safeIn_iff`,
`ra_validIn_iff` and `ra_semIn_iff` use the [source correspondence][rasrc].
Safety is checked through erasure at known RA holdings. Effects and the two
equation relations are unchanged. This gives no equality of RA machine
traces or histories. For a closed derivation on the non-atomic machine, see the
[ghost-free RA triples](../ssa-v2/comparisons/ra-ghost-free.md). Their
entry and exit conditions, and the hypotheses of atomic soundness,
remain separate.

## Check a total typing

The identity label returns its incoming unit value. The input and exit
label types both require the empty resource and promise read-only,
deterministic and nonblocking behavior. The proof combines safety of return with the effect rule
for the stoup variable. Run this from the repository root.

```sh
lake --wfail build +Silmaril.SSA.NativeRunContracts.RA +Silmaril.Proofs.SSA.NativeRunContracts.Regression
lake env lean -DwarningAsError=true -DautoImplicit=false --stdin <<'LEAN'
module

import Silmaril.SSA.NativeRunContracts.RA

open SSA SSA.NativeRunContracts SSA.Designated.Ref
open SSA.Designated.SC.Std (thr)
open SSA.Vff77e904.SC.Std (eff)
open scoped SSA.ProdAlg

noncomputable section

private abbrev L : LTyR (thr ℕ).parts [] (.arr .unit) := .arr .unit .emp .one
private abbrev j : SSA.Vff77e904.Ref.CJudg (thr ℕ) (eff ℕ) :=
  .lab .tot L (.stoup (ξ := .nil)) L

example : (validContract (sc (thr ℕ)) j).Valid := by
  apply (safety_effects_iff _ _).2
  exact ⟨labelSafety_iff.2 (SSA.Designated.Ref.SafeRel.ValidLab.stoup
    SSA.V5f8fd950.Ref.scTotCl_ret L), SSA.V4b3f8f5b.SC.CEffLabR.stoup L⟩

end
LEAN
```

## Use standard soundness

The following optional example takes a derivation in the standard
model. It imports the two versioned soundness headers and supplies
the same pool equality at both flags. It accepts any rule selection.

```sh
lake --wfail build +Silmaril.SSA.NativeRunContracts.RA \
  +Silmaril.SSA.Krishnaswami7f394f5c.Std.TotCl.Thms \
  +Silmaril.SSA.Krishnaswami7f394f5c.RA.SafetyRunsTotCl.Thms
lake env lean -DwarningAsError=true -DautoImplicit=false --stdin <<'LEAN'
module

import Silmaril.SSA.Krishnaswami7f394f5c.Std.TotCl.Thms
import Silmaril.SSA.Krishnaswami7f394f5c.RA.SafetyRunsTotCl.Thms
import Silmaril.SSA.NativeRunContracts.RA

open SSA SSA.NativeRunContracts
open SSA.Designated.SC.Std (thr poolEqRuns specs specs_valid ax)
open SSA.Vff77e904.SC.Std (eff)

variable {A : Type} [DecidableEq A] [Infinite A]
  {R : Bool → SSA.V029ee33c.Ref.CRule → Prop}
  {j : SSA.Vff77e904.Ref.CJudg (thr A) (eff A)}

example (d : SSA.V029ee33c.Ref.CDerOn (specs A).lift (eff A) (ax A) R j) :
    (semContract (sc (thr A)) (fun _ => poolEqRuns A) j).Valid :=
  (sem_iff _ j).2 (SSA.V7f394f5c.SC.Std.CDerOn.sound_std d)

example (d : SSA.V029ee33c.Ref.CDerOn (specs A).lift (eff A) (ax A) R j) :
    (semContract (ra (SSA.RAV.overT A) (thr A)) (fun _ => poolEqRuns A) j).Valid := by
  rw [ra_sem_eq]
  exact (ra_semIn_iff (SSA.RAV.overT A) specs_valid _ j).2 (SSA.V7f394f5c.RAV.sound_ra_std d)
LEAN
```

## What the checks exercise

The [regression module][regression] tests both modes, a fitting start and known RA lifts.
A mixed label loses a promised tag at just one exit. It stays safe but
fails validity. Two terms returning different exits satisfy the equality
`EqSemRuns.ofValid` and fail `poolEqRuns`, for both regions and labels.
This test deliberately assigns different equalities to the flags. The
standard derivation above uses pool equality at both flags. Separate
abstract holding tests show reflection without a section and failure when
a known holding is missing.

For an optional fresh kernel replay, run the following after the
first build. It rechecks the entire imported proof closure and can
take substantially longer than the scoped build.

```sh
lake env leanchecker --fresh Silmaril.Proofs.SSA.NativeRunContracts.Regression
```

[regression]: ../../../Silmaril/Proofs/SSA/NativeRunContracts/Regression.lean
[defs]: ../../../Silmaril/SSA/NativeRunContracts/Defs.lean
[readings]: ../../../Silmaril/SSA/NativeRunContracts/Readings.lean
[holdings]: ../../../Silmaril/SSA/NativeRunContracts/Holdings.lean
[thms]: ../../../Silmaril/SSA/NativeRunContracts/Thms.lean
[ra]: ../../../Silmaril/SSA/NativeRunContracts/RA.lean
[judg]: ../../../Silmaril/SSA/KrishnaswamiStep2/Conc/Rules/Defs.lean
[sc]: ../../../Silmaril/SSA/KrishnaswamiStartedSC/Conc/TotClSound/Defs.lean
[safety]: ../../../Silmaril/SSA/KrishnaswamiDesignations/Conc/Safety/Defs.lean
[total]: ../../../Silmaril/SSA/KrishnaswamiStartedTotal/Conc/TotBelow/Defs.lean
[effects]: ../../../Silmaril/SSA/KrishnaswamiDetRuns/Conc/EffOrder/Defs.lean
[eq]: ../../../Silmaril/SSA/StandardClosedRuns/Institution/Thms.lean
[rasrc]: ../../../Silmaril/SSA/KrishnaswamiStartedRA/SafetyRunsTotCl/Thms.lean
