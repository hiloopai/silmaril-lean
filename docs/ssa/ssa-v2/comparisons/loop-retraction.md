# Changing a loop’s representation with a pure map back

[Neel Krishnaswami](../../../../NOTICES/KrishnaswamiSSA/README.md)
gives a derivation by hand in *ssa-v2*, `notes/concurrent/ghost.md`,
case (b), lines 293–318 at `160b170496130716d9d78849209f18feb0a1a2ce`.
Only this note changed from `3548d4609196fb85f5663512b73679f7edd3fe5a`.
Both have Lean tree `32a3dc5f020d880d7877349d0983d1034889f428`.

Silmaril proves the [syntactic rule with explicit typing premises and
its five-observation SC counterpart][api]. Neither adds a rule to the
calculus. The forward map can have effects and several results.

## What to prove at one iteration

Let `M` describe the old entries and `M'` the new ones. Write `h`
for the conversion to the new representation and `π` for the pure
map back. In `h.ssubst π`, execution starts with `h`. Let `t` and
`u` be the respective loop bodies, with common exit `s`.

1. At `M`, running `h` and then `π` equals the identity jump.
2. At `M'`, run `u` and apply `π` to its backedge only. This must
   equal applying `π` first and running `t`.

Then the old loop `x = fix s t` equals `h` followed by the new
loop `y = fix s u`. Uniformity first gives `y = π.ssubst x`.
Putting `h` in front cancels the round trip. There is no requirement
that `π` followed by `h` be the identity.

## Choosing a theorem

Import `Silmaril.SSA.LoopRetraction.Thms` and use `SSA.LoopRetraction`.
Both routes check the exit, both bodies, both maps and the two equations.
The note’s displayed rule leaves the typing of `s` implicit.

| Evidence | Additional premises | Result |
| --- | --- | --- |
| [Guarded derivations][rules] at either equation flag | `Steps R b`, either `fixUnif` or `fixUnifN` with `π.KeepsNames M'`, and the three typings below | `derive` constructs the exact `CDerOn` equation at the same flag, specifications, effects, axiom family and rule selection. |
| Valid labels and equations in `EqSem.poolR` | Equivariance, no invention of names, W1, locality and `π.KeepsNames M'` | `onRuns` gives mutual comparison including joint deadlock. It needs no syntactic substitution, I0 or assumption that all outer rules are sound. |

**Why the typing checks matter.** The equation rules can change effect
annotations. An equation need not supply separate partial typings at
the displayed effects. [`Composites`][defs] checks `h.ssubst π`,
`π.ssubst x` and `h.ssubst y`. The proof keeps a binding explicit
in the middle, so it never asks for a typing of `h.ssubst (π.ssubst x)`.

- Supply the three typings directly, including proofs with active
  read-only invariance. For equations written with explicit bindings,
  `cancel` needs only the projected typing in addition to those of
  `x`, `h` and `π`.
- Alternatively, `Composites.of_noRoInv` builds all three by
  [concurrent S4][s4]. Only the typings of `h` and `π` need a
  subset of the target rules excluding `roInv`. Supply `StoupRules`
  for the target. For all rules, `StoupRules.all` takes substitution
  closure of the laws. No restriction on the loop bodies is needed.

Whether the shorter syntactic premises in the note always suffice
with active `roInv` remains open. These typing tests are sufficient.
Failure of a test would not exclude every derivation of the equation.

**Why the name check is on the new entries.** Uniformity is used with
the loops in reverse order. At each admitted new entry the names in
that entry must occur in the environment, the projected entry or the
owned part. Purity alone does not imply this condition. See
[Krishnaswami’s uniformity theorem][unif], the
[general counterexample](outer-uniformity.md) and the
[standard-heap tests](uniform-derivations.md).

## Worked derivation

Represent an entry with either of two tags. Enter by the first tag.
Project either tag to the same old entry. Only the body comparison
and the ordinary loop typings are inputs. This inner derivation
checks the three composites directly.

```lean
module
import Silmaril.SSA.LoopRetraction.Thms

namespace SSA.Lockset.Ref
open SSA.Designated.Ref hiding CDer
open SSA.Specified.Ref (OpSpecs)
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Interpretation A B W} {T : ThrModel I N}
  {Sg : OpSpecs T} {E : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m : S.LTy}
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m}
  {s : CTm T Γ ξ l (.lab k)} {t : CTm T Γ ξ (.prod k m) (.lab m)}
  {u : CTm T Γ ξ (.prod k (.prod m m)) (.lab (.prod m m))}

-- The new loop has two entry tags. Hide the tag by jumping to the same old entry.
example (ds : CDer Sg E Ax (.lab .part L s K))
    (dt : CDer Sg E Ax (.lab .part (.prod K M) t M))
    (du : CDer Sg E Ax (.lab .part (.prod K (.prod M M)) u (.prod M M)))
    (round : CDer Sg E Ax (.eqLab false (.prod K M)
      (u.ssubst (.pair (.fst .stoup) (.pair (.snd .stoup) (.snd .stoup))))
      (.pair t t) (.prod M M))) :
    CDer Sg E Ax (.eqLab false L (.fix s t) (.fst (.fix s u)) M) := by
  let h : CTm T Γ ξ (.prod m m) (.lab m) := .fst .stoup
  let π : CTm T Γ ξ m (.lab (.prod m m)) := .pair .stoup .stoup
  have dh : CDer Sg E Ax (.lab .part (.prod M M) h M) := .fst _ (.stoup _)
  have dp : CDer Sg E Ax (.lab .part M π (.prod M M)) := .pair _ (.stoup _) (.stoup _)
  have C : LoopRetraction.Composites Sg E Ax (fun _ _ => True) L M (.prod M M) h π
      (.fix s t) (.fix s u) :=
    ⟨(CDer.fst _ dp).toOn, (CDer.pair _ (.fix ds dt) (.fix ds dt)).toOn,
      (CDer.fst _ (.fix ds du)).toOn⟩
  exact (LoopRetraction.derive (LoopRetraction.Steps.all false) (.inl trivial)
    (.pair .stoup .stoup) ds.toOn dt.toOn du.toOn dh.toOn dp.toOn C
    (.andBeta1 trivial C.back (.stoup trivial .part)) round.toOn).toCDer

end SSA.Lockset.Ref
```

Save as `Client.lean`. From the repository root run

```sh
m=Silmaril.SSA.LoopRetraction.Thms
lake build --wfail +$m
lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean
lake env leanchecker --fresh $m
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 LoopRetraction
```

## Limits of the other two arguments

- **Case (a).** If the forward conversion equals a pure map, the
  note proposes composing existing congruences with [uniformity][unif].
  Reverse refinement `LeRet.unif'` has no name guard. Forward
  `LeRet.unif` and two-way `EquivRet.unif` require it on the source
  invariant. Both directions retain the stated loop hypotheses.
- **Case (c).** A store can change the owned part while preserving
  the compatible frames. Krishnaswami conjectures simulation for
  a silent, terminating conversion with one result and no thread
  former, and a one-way result allowing many results. Matching
  each finite prefix does not construct one infinite run. Eliminating
  the store from each round, and the proposed connections to hiding
  and replacement, remain separate problems.

The note’s example of copying a heap counter to a parameter *while
continuing to write the cell* illustrates case (b). The client above
exercises the general rule with tags. It does not formalize that heap
program or assume unrestricted [outer soundness](../current.md#which-pool-equality).

[api]: ../../../../Silmaril/SSA/LoopRetraction/Thms.lean
[defs]: ../../../../Silmaril/SSA/LoopRetraction/Defs.lean
[rules]: ../../../../Silmaril/SSA/KrishnaswamiStageOps/Conc/Rules/Thms.lean
[s4]: ../../../../Silmaril/SSA/KrishnaswamiStageOps/Conc/MetaThen/Thms.lean
[unif]: ../../../../Silmaril/SSA/KrishnaswamiPoolContexts/Thread/PoolUnifR/Thms.lean
