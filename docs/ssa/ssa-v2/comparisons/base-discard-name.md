# Base S2 and S7 · Where may we discard a fresh name?

**Neel Krishnaswami**, *ssa-v2*, [notice][notice], revision
`80df7eaef18731316a51ccf036a32b6eb662b033`.
Compare `notes/lab-assertions.md` §§4.4, 4.8, 6.1,
`notes/lab-assertions-theory.md` §§1.3, 1.8 and
`lean/SSA/Ref/Sound.lean`. These are new syntactic results for the
base calculus. The pinned equations require both partial typings.

**Delete an unused generator at the head without losing any typing.
Placement matters on insertion.** For instance, when acquiring a
fresh cell, an unused generator can go before the address is chosen.
Putting it between that choice and the inhale loses every total
typing on inhabited inputs. Partial typing and the equation survive.

| Rule and direction | [API in `SSA.BasePreservation.DiscardName`][api] |
| --- | --- |
| S7, `newDiscard` left to right | [`contract`][contract] gives the equation and preserves mode, precondition, exit and grade. `Peel.contract` deletes any finite prefix. All derivations are allowed. |
| Right to left at the head | [`expand`, `of_wk`][expand] need a fresh-input or weakened typing of the body in the same mode, at **any** grade. `noInv` derives one if the original proof omits read-only invariance. Unconditional insertion from an arbitrary typing remains open. |
| S7, `newCommNew` | **Neither direction preserves totality in general.** [`total`, `acquire`, `exchange`, `swap_inner`, `swap_outer`][exchange] check both orientations of the rule for the two placements. [`two_names`, `no_total`][room] rule out all total proofs of the inner placement. General partial exchange remains open. |
| Parallel heads | [`thread`, `parallel`][par] preserve thread admissibility and allow simultaneous deletion in both threads and after the join. [`comparable`, `no_parallel_eq`][distinct] refute composite equality in **either** thread position, even with both typings. |
| S2, converse of `congNew` | [`weakening_iff`][reflection] equates weakening of all judgments with opening equations of unused generators on fresh inputs. `equation_iff` characterizes the closed equations. The unrestricted converse is open for the original contracts. |

Use `Std.model N` with infinite, decidable names and `HeapTypicality.effects N`.
The head typing theorems allow arbitrary action contracts and equation tables.
`equation_iff` and `close_eq` require an empty table. The exchange, parallel
and S2 tests use the five original contracts and empty table. The impossibility
of totality holds for **any** action contracts, effects and exit.

## Three distinctions

* **Head versus body.** To delete a generator, existentially hide its
  formal parameter. When a paired total inhale ignores the generated
  address, `avail` recovers global availability by choosing a name
  outside the environment and heap. On insertion, transfer the
  original grade back along `newDiscard`. With [imprecise allocation](base-abstraction.md)
  `Imprecise.scheduler` shows the prefixed program can even promise
  determinism when its open body cannot.
* **First versus last name.** For a total pair of generators followed by
  an inhale, the first address must work beside **every** heap. Only
  the last address may depend on that heap. If the acquired cell uses
  the first address, take a heap already owning it. This extends the
  [intervening stoup binding test](base-contextual-beta.md).
* **Closed versus open equality.** `close_eq` prefixes both sides
  using only weakened endpoint typings. This solves the closed
  comparison at every [candidate replacement site](base-address-test.md).
  Opening it would give the remaining fresh equation. With imprecise
  allocation `Imprecise.counterexample` rules out that equation even
  on fresh inputs. The separate [parallel test](base-par-beta.md)
  blocks just the spelling starting with a label binding.

## Public client

```lean
import Silmaril.SSA.BasePreservation.DiscardName.Thms
import Silmaril.SSA.BaseStructure.Standard.Footprints.Thms

open SSA SSA.Ref SSA.BaseStructure SSA.BasePreservation
open Escape (Addr Proven)
open DiscardName

-- Nested replacements and active read-only invariants are allowed.
example {Γ : Ctx SSA.Std.sig} {l : SSA.Std.sig.LTy} {m : Mode}
    {L : LTyR (SSA.Std.model ℕ) Γ l} {r : RTm (SSA.Std.model ℕ) Γ l .reg}
    {P : Assn (SSA.Std.model ℕ) Γ} {ε : Fx}
    (d : Standard.Footprints.WithFootprints (.reg m L r P ε)) :
    Proven (.reg m L (.new r.wk) P ε) :=
  (of_wk d.der (d.weaken Addr)).1

example (ε : Fx) :
    Proven (.eqReg (Limits.finish ℕ) (inside ℕ) (outside ℕ) .emp) ∧
      ¬ Proven (.reg .tot (Limits.finish ℕ) (inside ℕ) .emp ε) :=
  ⟨exchange ℕ, no_total ⟨(), SepAlg.emp, rfl⟩⟩

#check total ℕ
#check parallel
#check no_parallel_eq ℕ false
#check DiscardName.weakening_iff (N := ℕ)
```

```sh
mod=Silmaril.SSA.BasePreservation.DiscardName.Thms
lake build --wfail +$mod +Silmaril.SSA.BaseStructure.Standard.Footprints.Thms
lake env leanchecker --fresh $mod
make check CHECK_TARGETS="+$mod"
```

[notice]: ../../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../../Silmaril/SSA/BasePreservation/DiscardName/Thms.lean
[contract]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/DiscardName/Contract.lean
[expand]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/DiscardName/Expand.lean
[room]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/DiscardName/Room.lean
[exchange]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/DiscardName/Exchange.lean
[par]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/DiscardName/Parallel.lean
[distinct]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/DiscardName/Distinct.lean
[reflection]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/DiscardName/Reflection.lean
