# Base S2 · Reserving keys through ghost rules and effect transfer

**Neel Krishnaswami**, *ssa-v2*, [notice][notice], revision
`80df7eaef18731316a51ccf036a32b6eb662b033`.
Compare `notes/lab-assertions.md` §§3, 4.10 and 6.1,
`notes/lab-assertions-{theory,proof}.md` §1.3 and
`lean/SSA/Ref/{RulesTotal,Replace,Sound}.lean`. These proofs are new.

**The [isolated-cell comparison][test] holds if the ghost typing
premises never acquire a reserved key.** This test preserves all three
effect predicates through both equality-based effect rules. Another
route takes an ordinary total typing and an equation to a *partially*
typable program. With the code tests below, neither premise needs an
effect guarantee or a restriction on the derivation.

## Which claims follow?

All results use the original `Ref.Der`, `Std.specs` with its five contracts
and empty equation table, `HeapTypicality.effects` and infinite decidable names.
See [`SSA.BasePreservation.GhostKeyTransfer`][api] and the [definitions][defs].

| Input | Conclusion |
| --- | --- |
| Original availability, availability at a new name, or room after releasing a heap free of the reserved keys | [`Reservation.avail`, `availNu`, `room`][markers] give a **compatible choice** free of those keys. `Uniform.keeps` uses [agreement][uniform] to cover **every** choice. |
| One typing with the local `Keeps` checks | [`region`, `label`][replay] carry key exclusion from input to exits, in either mode, at the original grades. Includes both forms of fix, `opFresh`, active invariance, all forms of inhale and partial parallel. [Effect transfer][restriction] checks the recipient and partial donor typings. The old equation is unrestricted. |
| Exact input, unique output per witness, witness allocated on enabled inputs | [`comparison`][comparison] proves the original specification equation from a checked total nonblocking typing, on any subdomain after any substitution. `isolated` needs only the checked one-address trial. `retype` itself needs neither uniqueness nor totality. |
| Ordinary total typing at **any** grade and an equation at the ordinary exit to code passing `Fixed true` | [`fixed_trial`, `staged_trial`][donors] solve the trial if the receiver passes `Fixed false`. `staged_trial` tests both spellings **after** [staging][stage] up to allocation. Later allocation can require `opFresh`. `fixed_equation` works at any substitution and also permits a [confined][confined] receiver. Use `ProducerTest.call` for any separately typed caller. |

## Applying the tests

* `vacant σ` excludes from the owned heap **keys** visible only in the
  new context. In the trial this is one address. Pointers and values
  may still mention it. `Lift` carries the same reservation under
  binders, including hidden witnesses and variants.
* `Checked.step` uses the original rule and checked premises.
  [`Keeps`][ops] tests an enabled input and a heap offered beside the
  **same frame**. Observation can vary its footprint at a fixed witness.
  Inhale can add a footprint, including after exhale or generation.
  Equations, read-only subtrees and exits already excluding the keys
  can be used whole. `Checked.der` forgets the certificate.
* `Checked.uniform` has an easier test. For total acquisition, invoke
  the original rule's side condition on a hypothetical heap of numbers
  covering the ambient domain and reserved keys. An available footprint
  must miss both. If all choices agree on avoidance, every footprint
  is safe. For a partial unpaired inhale, check the framed postcondition
  directly. No physical reservation or inverse program is needed.
* [`receiver` and `provider`][fixed] construct certificates from
  arbitrary derivations. Both code tests accept fixed observation keys
  or an observation returning directly to its label (`Fixed.bind`).
  The receiver permits any inhale whose possible heaps have the same
  keys across witnesses, including a refill or acquisition at a new
  name. The donor excludes inhale and parallel. Its partial typing
  follows from the equation. `donor` also accepts a manually checked
  partial donor if a total typing at the stronger exit is available.

**Limit.** The source weakening argument handles freshness on entry.
Replacement also requires freshness on return. Availability alone does
not give the universal premise used here. A ghost inference on a
non-read-only path may offer a reserved key absent on entry.
[Direct retyping can fail][stage] even when the equation holds.
Staging here leaves existing label bodies and allocation continuations
unchanged. No proof or countermodel for unrestricted S2 follows.
No parallel congruence or threaded weakening is assumed.

## Public client

```lean
import Silmaril.SSA.BasePreservation.GhostKeyTransfer.Thms

open SSA SSA.Ref SSA.Std SSA.BaseStructure SSA.BasePreservation Escape GhostKeyTransfer

-- Apply the comparison to a hidden cell at the original trial.
example {Γ : Ctx sig} {p : Parameters.Code ℕ Γ}
    (h : ∀ γ, (p.P.sat γ).Nonempty → IsolatedCell.Hidden p.Q γ)
    (d : Checked (vacant (Subst.ofRen (Ren.wk (Γ := Γ) (A := Addr)))) (ProtectedNames.trial p)) :
    Proven (ProducerTest.fresh p) :=
  isolated h d

-- Replay a real refill inference. Q can return any value and change cell contents.
example {Γ Δ : Ctx sig} {l : sig.LTy} {A B : sig.Ty}
    {G : Assn (model ℕ) Δ} (g : Reservation G) {L : LTyR (model ℕ) Γ l}
    {P : Assn (model ℕ) (A :: Γ)} {Q : Assn (model ℕ) (B :: A :: Γ)}
    {F : Assn (model ℕ) Γ} {r : RTm (model ℕ) (B :: A :: Γ) l .reg}
    (e : Tm sig .pure Γ A) (hd : ∀ γ, (P.fam γ).Determinate)
    (room : P.Room Q) (keys : AllocationKeys.FixedKeys Q.ex) {ε : Fx}
    (d : Checked G (.reg .tot L.wk.wk r ((Q.star F.wk.wk).and (Assn.eqTop e).wk) ε)) :
    Checked G (.reg .tot L (.exhale A P (.inhale B Q r)) ((P.subst e).star F)
      (Fx.detNb.both (Fx.none.both ε))) :=
  Checked.uniform g (.refillTotal (𝓔 := HeapTypicality.effects ℕ) (ε := ε) e hd room d)
    (fun _ h => (g.lift (.next h)).fixed keys)

-- No restriction on the equation that supplies the effect.
example {Γ : Ctx sig} {l : sig.LTy} {G P : Assn (model ℕ) Γ} (g : Reservation G)
    {L : LTyR (model ℕ) Γ l} {r s : RTm (model ℕ) Γ l .reg} {ε : Fx}
    (d : Checked G (.reg .tot L r P Fx.none)) (e : Proven (.eqReg L r s P))
    (a : Checked G (.reg .part L s P ε)) :
    Proven (.reg .tot (L.and G) r (P.and G) ε) :=
  region g .here (Checked.uniform g (.eqEffectReg d (.eqReg e) a) trivial)

-- Neither input proof needs an effect guarantee or a rule restriction.
example {Γ : Ctx sig} {p : Parameters.Code ℕ Γ}
    {s : RTm (model ℕ) (Addr :: Γ) (.arr p.A) .reg}
    (key : AllocationKeys.Allocated p.P p.Q) (receiver : Fixed false p.c) (donor : Fixed true s)
    (d : Proven (.reg .tot ((LTyR.arr p.A (Standard.freshExit p.Q) .one).wk (A := Addr))
      p.c.wk (p.P.wk.and .fresh) Fx.none))
    (e : Proven (.eqReg ((LTyR.arr p.A (Standard.freshExit p.Q) .one).wk (A := Addr))
      p.c.wk s (p.P.wk.and .fresh))) :
    Proven (ProducerTest.fresh p) :=
  fixed_trial key receiver donor d e
```

```sh
mod=Silmaril.SSA.BasePreservation.GhostKeyTransfer.Thms
lake build --wfail +$mod
lake env leanchecker --fresh $mod
make check CHECK_TARGETS="+$mod"
```

[notice]: ../../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../../Silmaril/SSA/BasePreservation/GhostKeyTransfer/Thms.lean
[defs]: ../../../../../Silmaril/SSA/BasePreservation/GhostKeyTransfer/Defs.lean
[markers]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/GhostKeyTransfer/Markers.lean
[uniform]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/GhostKeyTransfer/Uniform.lean
[ops]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/GhostKeyTransfer/Operations.lean
[replay]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/GhostKeyTransfer/Replay.lean
[restriction]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/GhostKeyTransfer/Restriction.lean
[comparison]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/GhostKeyTransfer/Comparison.lean
[fixed]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/GhostKeyTransfer/Fixed.lean
[donors]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/GhostKeyTransfer/Donors.lean
[test]: base-isolated-cell.md
[stage]: stage-isolated-observations.md
[confined]: base-protected-names.md
