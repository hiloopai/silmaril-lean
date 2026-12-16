# Implementations of actions

[Neel Krishnaswami](../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
Compare §7 of `notes/lab-assertions.md`, §§7.1–7.2 of
`notes/lab-assertions-theory.md` and `notes/lab-assertions-proof.md`,
and the open threaded extension in `notes/concurrent/theorems.md` §6.4.
Krishnaswami supplied the calculi, rule tables and sequential outlines.
The proofs and restrictions below are Silmaril extensions.

## Comparison

| Claim | Result and boundary |
| --- | --- |
| H1 and exact H2, sequential | [ImplementationMaps](../../ssa-implementation-maps.md). `preserve` translates entire `Der` trees. A body sees the argument but cannot read the contract ghost. `typed_call` frames its total contract and binds its return to the translated continuation. `Logic.entails` follows from conjunction preservation. Semantic value equality, fresh primitives, ghost side conditions, axiom instances and fresh-name exchange must survive. Additional primitive commutations, including any action-specific havoc laws, need axiom images. |
| H2 up to a private reset | [RepresentationHavoc](../../ssa-representation-havoc.md). `derivedRegion` and `derivedLabel` require separate implementation proofs. `sletAfter` needs absorption by the first continuation. `Cache.after_havoc` and `Cache.counterexample` separate equality after reset from raw equality. `ImplementationMaps.Rules.after` transports an already substituted equation and still needs exact axiom images. See the [syntactic counterexample and repair](#equations-after-a-private-reset) to the unrestricted extension left open in §7.1. |
| H3, the two §1.5 effect languages | [Generators](../../../../../Silmaril/SSA/ImplementationDerivations/Generators/Thms.lean). Finite union replaces each action, including a wildcard, by a finite set. Generator comparison under the precondition suffices for `actions_covered`. `actions_all` tests predicates on the whole image. `regex_matches` identifies the language of regular substitution with ordered products of generator languages, and `regex_le` preserves inclusion. Closure alone gives no read-only guarantee. Derivation transport requires the effect predicates at annotation sites in both directions. |
| H4, sequential | [Model and satisfaction](../../ssa-implementation-maps.md#pulling-back-the-model). The reduct faults on fault, empty outcomes or divergence. `contract_valid` uses total typing and nonblocking. `reduct_out` compares supported trees on safe source inputs. `divergent_fault` rules out unconditional reflection. Freshness, commutations and global attributes require separate checks. `represented_iff` needs progress and, for total mode, no blocked branches. `Rules.reduct_sound` interprets a derivation with a sequential conclusion. Semantic validity alone gives no derivation. |
| Threaded H1–H4 | [Rules.preserve](../../../../../Silmaril/SSA/ImplementationDerivations/Thms.lean) proves the syntactic extension below. [fromReduct_term](../../../../../Silmaril/SSA/ImplementationDerivations/Bridge/Thms.lean) identifies both translations on shared syntax. A claim of unconditional pool equality from H4 would be false. See [the interfering peer](../../../../../Silmaril/SSA/ConcurrentMorphisms/README.md) and the separate simulation hypotheses there. |
| Scope of the signature map | Changing data sorts or erased label shapes remains a research problem. The sequential map supports predicate representations on a shared carrier. The threaded map fixes pure data, formula levels, resource predicates and the scheduler choice while allowing distinct ordinary machines, contracts, axiom sets and effect algebras. |

## Equations after a private reset

[ImplementationReset](../../../../../Silmaril/SSA/ImplementationReset/Thms.lean)
tests the proposed weakening of H2. In the standard heap, one program
reads a public zero and refreshes a private cache. The other returns
zero without refreshing. Resetting the cache makes the equation valid.

| Test | Evidence in `SSA.Ref.ImplementationReset` |
| --- | --- |
| All generators | `remaining_rules` verifies the identity implementation apart from the single source equation. `axiom_image` proves its image after a precise reset. `axiom_instances` handles every substitution and separating frame. The target admits just the reset equation, proved sound by `target_valid`. |
| Composition fails | `source_derivation` follows the raw equation by a cache read. With a stale 1 in the cache the results are 0 and 1. `distinguished` proves the final reset retains these different numbers, even modulo renaming. Hence `not_derivable`. The raw source axiom is **not valid in this heap**. Separately, `not_congruent` refutes closure of reset equations under stoup-let entirely within the sound target, with total typings for the programs and reader. `reset_typed` types the reset at either boundary. |
| Sufficient repair for arbitrary derivations | [Recovery.cancel](../../../../../Silmaril/SSA/ImplementationReset/Recovery/Thms.lean) uses a typed left inverse on the axiom’s exit contract and the typings of the raw and reset endpoints. `firstExit` decodes an injection into a pair. `restore` reconstructs the exact morphism from these generator checks. `preserve` then transports any `Der`. `no_recovery` excludes this route for the cache. |

A lossy reset requires restrictions on clients, for instance the absorption
premise of `sletAfter`. The example refutes allowing **arbitrary** clients.
A general system for tracking which private locations may be observed at
intermediate exits, including recursive ones, remains open.

## Threaded proof

In `SSA.Ref.ImplementationDerivations` the [conditions](../../../../../Silmaril/SSA/ImplementationDerivations/Defs.lean)
are on generators. `instantiate` reduces the contract test to one open total
typing if the target axioms admit value substitution. Retain fresh actions.
For retained primitives match the instantiated precondition, postcondition
and effect. Require a target axiom or a proof at flag `false` for each source
axiom, and prove fresh-name exchange for expanded calls at typed endpoints.

[The induction](../../../../../Silmaril/Proofs/SSA/ImplementationDerivations/Rules.lean)
covers all 116 `CDer` constructors. In particular `eqEffectReg` and
`eqEffectLab` still use flag `false`. The [34 laws](../../../../../Silmaril/Proofs/SSA/ImplementationDerivations/Laws.lean)
include recursive typing premises. Local bodies preserve the restrictions
on `forkFirst` and `forkPast`. The translation preserves both substitutions,
handle and lock ownership, precision, levels and the no-held-lock tests.
`Rules.region`, `label`, `regionEq` and `labelEq` retain the mode or flag.

`fromReduct` uses the very bodies of a sequential map, with the scheduler
kept and no parallel join in any body. `fromReduct_local` discharges locality
if they also exclude inhale. The remaining generator tests still apply.
`Rules.sound` invokes target soundness with an equality satisfying each
flag’s laws and preserving effects at `false`. It interprets the **translated**
judgement only. The induction is specific to the pinned rules. Subsequent
revisions require separate proofs.

## Public clients

Run `lake build --wfail +Silmaril.SSA.ImplementationDerivations.Thms`,
then `lake env lean -DwarningAsError=true Client.lean` with the following
contents. The premise allows an arbitrary proof of the source equation.

```lean
module
import Silmaril.SSA.ImplementationDerivations.Thms

open SSA SSA.Ref SSA.Nom SSA.Ref.ImplementationDerivations
open scoped ProdAlg

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
  {I : Model N S W} {T : ThrModel I} {B : Runtime I}
  {E : CEffAlg T} {D : CEffAlg (B.threads T)}
  {F : Translation T B} {G : Effects B E D}
  {U : Specs I} {V : Specs B.model} {X : CAx T} {Y : CAx (B.threads T)}

example (h : Rules F G U V X Y) {Γ l L P b f v c}
    {r s : CTm T (S.etrg f :: Γ) l .reg} (body : F.body f = some c)
    (d : CDer U E X (.eqReg b L (.op f v r) (.op f v s) P)) :
    CDer V D Y (.eqReg b L
      (.slet (.lam (F.term r)) (c.subst (ImplementationMaps.argument v)))
      (.slet (.lam (F.term s)) (c.subst (ImplementationMaps.argument v))) P) := by
  simpa only [Translation.term, body, call] using h.regionEq d

#check fromReduct_term
#check instantiate
#check Generators.regex_matches
```

For the sequential test build `+Silmaril.SSA.ImplementationReset.Thms`
and check this separate client in the same way.

```lean
module
import Silmaril.SSA.ImplementationReset.Thms

open SSA.Ref SSA.Ref.ImplementationReset

-- All three programs, including the observing continuation, are total.
example : Der (theory true) effects
    (.reg .tot finish (.slet reader left) start SSA.Fx.none) :=
  .sletReg (reader_typed true) (endpoints true).1

#check axiom_instances
#check not_congruent
#check Recovery.firstExit
#check Recovery.preserve
```
