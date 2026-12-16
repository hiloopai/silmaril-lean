# Base S7 · Contextual β and its converse

Neel Krishnaswami’s *ssa-v2*, `notes/lab-assertions.md` §6.1 and
`notes/lab-assertions-theory.md` §§1.6–1.8, 8.3, at
`80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md).
These new proofs classify β at **subterms** of the pinned `Ref.RTm`.
The conclusions are derivations in `Ref.Der`. The results use the
[earlier root theorems][root] and [sequential lifting][lift].

## Which typing follows?

Names are in `SSA.BasePreservation`. [`Contract r s`][pass] relates
the redex to its contractum, including jumps to lambdas, value
lets, pair and injection elimination, stoup lets, label projections
and fix unfolding. It allows several disjoint replacements in one
pass, through value and label binders, both loop arguments, every
sequential ghost and the continuation of `par`. Its two threads
stay fixed. Expansion reads the same relation backwards.

| Syntax and source proof | Direction and evidence |
| --- | --- |
| Refined, `Regular` | [`contract_reg`, `contract_lab`][ctx] preserve the exact mode and grade or label type on **contraction**. Require `Structural`, `ArrowBounds` and reflection of effect comparison. `Contract.heap_reg` and `heap_lab` discharge the laws for the heap effect table with any contracts. |
| Refined, `Standard.NoInv` | `Contract.loose_reg`, `loose_lab` keep the mode, stoup and assertions on **contraction**. They forget the final grade or entry effects. |
| Embedded λ_lab, original heap table and contracts | [`Contract.reflect`][real] constructs a λ_lab reduct and a proof of `LEqv`. `partial_reg`, `partial_lab` preserve the exact **partial** judgment in **both directions**, with all 123 rules. `real_reg`, `real_lab` preserve the **original mode and grade** and derive equality on contraction from `NoInv`. These combine the new mode proof with `lift_heap` and its regrading consequences. |
| Refined, unrestricted contraction | **False.** [`Limits.under_lam`, `read_failure`][limits] contract stoup β inside a lambda. The total redex uses the [read-only invariant][read]. The reduct has no typing in either mode at any entry grade, and no equation with the redex there. |
| Refined, total expansion | **False even from a regular typing.** `Limits.under_new`, `adjacent_total`, `no_total` exclude every total typing of the expanded term with inhabited precondition. `separated_partial` still derives the partial typing at the same grade **and** the equation. |

`Regular` excludes `roInv`, `eqEffectReg` and `eqEffectLab`.
`NoInv` excludes only `roInv`. The contextual proof follows the
actual typing, using `Contract.wk` at existential closure and the
variant of total fix. Contraction cannot split the paired commands
in `refillTotal` or `newInhaleTotal`.

For the reverse test, generate a fresh address and inhale its zero
cell. The address avoids the support of the heap, so the two
commands together satisfy `AvailNu`. Insert an identity stoup
binding between them. Now standalone inhale needs room even beside
a heap already owning that address. `split_needs_availability`
extracts this requirement from **any** total derivation with an
inhabited input, including those using effect transfer and frames.
An equation by itself cannot restore a total typing.

**Scope.** The positive pass concludes in ordinary `Der`. It does
not certify regularity for a second pass. The partial equivalence
requires the *expanded* code to be embedded. The two negative
results use genuine ghosts. No general converse for total embedded
code or classification of the other §6.1 equation schemas follows.

## Public client

```lean
import Silmaril.SSA.BasePreservation.Limits.Thms
import Silmaril.SSA.BasePreservation.Real.Thms

open SSA SSA.Ref SSA.BaseStructure SSA.BasePreservation

example (ε : Fx) :
    ¬ Der (SSA.Std.specs ℕ) (HeapTypicality.effects ℕ)
      (.reg .tot (Limits.finish ℕ) (Limits.separated ℕ) .emp ε) :=
  Limits.no_total ℕ _ _ _ ⟨PUnit.unit, SepAlg.emp, rfl⟩

example {Γ : Ctx SSA.Std.sig} {l k : SSA.Std.sig.LTy} {A : SSA.Std.sig.Ty}
    {L : LTyR (SSA.Std.model ℕ) Γ l} {M : LTyR (SSA.Std.model ℕ) Γ (.arr A)}
    (t : RTm (SSA.Std.model ℕ) (A :: Γ) l (.lab k)) (r : RTm (SSA.Std.model ℕ) (A :: Γ) k .reg)
    (d : On (SSA.Std.specs ℕ) (HeapTypicality.effects ℕ) Regular (.lab .tot L (.lam (.slet t r)) M)) :
    Der (SSA.Std.specs ℕ) (HeapTypicality.effects ℕ) (.lab .tot L (.lam (r.ssubst t)) M) :=
  (Contract.lam (.reg (.slet t r))).heap_lab d

#check Contract.partial_reg
#check Contract.real_lab
```

```sh
for part in Limits Real; do
  mod=Silmaril.SSA.BasePreservation.$part.Thms
  lake build --wfail +$mod
  lake env leanchecker --fresh $mod
done
```

[root]: ../../ssa-base-structure.md
[lift]: ../../ssa-sequential-exits.md
[pass]: ../../../../../Silmaril/SSA/BasePreservation/Context/Defs.lean
[ctx]: ../../../../../Silmaril/SSA/BasePreservation/Context/Thms.lean
[real]: ../../../../../Silmaril/SSA/BasePreservation/Real/Thms.lean
[limits]: ../../../../../Silmaril/SSA/BasePreservation/Limits/Thms.lean
[read]: ../../../../../Silmaril/SSA/BaseStructure/Read/Thms.lean
