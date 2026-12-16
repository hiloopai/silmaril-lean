# Base S7 · When the invariant crosses a label call

Neel Krishnaswami’s *ssa-v2*, `notes/lab-assertions.md` §6.1
and `notes/lab-assertions-theory.md` §§1.6, 1.8, 8.3, at
`80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md).
These are new results for the pinned `Ref.Der`. The notes pose
the reverse direction as a question.

| Stoup β at a fixed contract | Result |
| --- | --- |
| From substitution to binding by closing and combining label entries | [Sufficient without read-only invariance](base-stoup-expansion.md). **False in general**, even with one call, root expansion, partial mode and no required effect. [`no_region`, `no_label`][api] exclude every intermediate type. |
| Starting proof | [`substituted`, `substituted_label`][api] give totality, determinism and nonblocking. `needs_invariance` and `label_needs_invariance` exclude every typing omitting `roInv`. |
| Equations at that same contract | [`no_region_equation`, `no_label_equation`][api] exclude **any** other endpoint. By symmetry the expansion cannot appear on the right either. |
| From binding to substitution | [Separate contraction failure](base-contextual-beta.md) with active read-only invariance. The two failures use different programs. |

## Why one occurrence suffices

The [receiver][terms] starts with one zero cell, exhales it, inhales
a zero cell at an arbitrary address and passes that address to
`dispose`. The label observes unit with assertion `top`, exhales
the addressed cell and returns unit. The exit requires `emp`.
The location inhale is available beside every finite heap. The unit
observation is functional and each unit exhale is determinate.

* [After substitution][round], check the call with a permissive exit.
  Arrow β and the observation law expose a matching inhale and exhale.
  Cancellation and `eqEffectReg` give the inner round trip the effect
  of returning unit. Now `roInv` keeps the **empty** heap across that
  whole trip. The first exhale is outside the invariant.
* [With the binding][test], the label must accept a singleton actually
  delivered by the receiver. The observation premise must still hold
  after enlarging its `top` part by a fresh cell. On this larger heap
  the continuation exits. Its typing must also preserve that extra cell
  as a frame of the original singleton. Hence the exit contract must
  admit a nonempty heap.
* The [induction][rules] checks both sides of equations and every typing
  rule. [Exiting runs][runs] from nonempty heaps to the empty heap
  exclude an outer `roInv` or a nonempty external frame, for both the
  whole program and the called label. Krishnaswami’s
  `RTm.den_ssubst` gives identical computation trees for the two forms.

The positive typings use `Std.specs` and `HeapTypicality.effects`.
The negative results keep `Std.specs` (including its empty axiom
table) and allow any base effect algebra. Supply an environment to
exclude an uninhabited context. The test uses ghost instructions.
It does not settle expansion for embedded λ_lab with unrestricted
proofs, other equation schemes, or rewrites inside parallel threads.
Parallel rules in a competing base derivation are allowed.

## Public client

```lean
import Silmaril.SSA.BasePreservation.Invariant.Thms

open SSA SSA.Ref SSA.BasePreservation.Invariant

example :
    let L := emptyExit ℕ (Γ := [loc])
    Der (SSA.Std.specs ℕ) (HeapTypicality.effects ℕ)
        (.reg .tot L ((receiver ℕ).ssubst (dispose ℕ)) (cell ℕ) Fx.detNb) ∧
      ¬ Der (SSA.Std.specs ℕ) (HeapTypicality.effects ℕ)
        (.reg .part L (.slet (dispose ℕ) (receiver ℕ)) (cell ℕ) Fx.none) :=
  ⟨substituted, no_region (E := HeapTypicality.effects ℕ) (Γ := []) (PUnit.unit, 0) .part Fx.none⟩

example (m : Mode) (φ : Fx) :
    ¬ Der (SSA.Std.specs ℕ) (HeapTypicality.effects ℕ)
      (.lab m (emptyExit ℕ (Γ := [])) (.slet (dispose ℕ) (entry ℕ)) (.arr loc (cell ℕ) φ)) :=
  no_label (Γ := []) PUnit.unit m φ

#check label_needs_invariance
#check no_label_equation
```

```sh
mod=Silmaril.SSA.BasePreservation.Invariant.Thms
lake build --wfail +$mod
lake env leanchecker --fresh $mod
```

[api]: ../../../../../Silmaril/SSA/BasePreservation/Invariant/Thms.lean
[terms]: ../../../../../Silmaril/SSA/BasePreservation/Invariant/Defs.lean
[round]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/Invariant/RoundTrip.lean
[test]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/Invariant/Probe.lean
[rules]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/Invariant/Necessary.lean
[runs]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/Invariant/Failure.lean
