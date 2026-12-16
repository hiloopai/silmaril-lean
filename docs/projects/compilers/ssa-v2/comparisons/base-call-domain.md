# Base S2 · Which inputs matter to a replacement equation?

Neel Krishnaswami’s *ssa-v2*, [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md),
revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
Compare `notes/lab-assertions.md` §§4.8, 4.10 and 6.1 (S2, S7),
`notes/lab-assertions-theory.md` §1.3 and `lean/SSA/Ref/Sound.lean`.
These new proofs use the **unchanged** five contracts of `Std.specs`,
the empty equation table, `HeapTypicality.effects` and the base one-name rule.

**Only callable inputs where a private name escapes and a new name
becomes visible can obstruct weakening.** This holds for derivability
of the equation, even if there is no way to retain replacement as
the final inference. The earlier [exit test](base-live-names.md)
ranges over all producer inputs.

| Claim | [API in `SSA.BasePreservation.CallDomain`][api] |
| --- | --- |
| Repair a single comparison | [`localize`][restrict] needs a total nonblocking producer at the new exit only on a smaller owned input covering the desired calls. Keep both original programs, their exits and the frame. |
| Which comparisons remain? | Given the three ordinary reindexed typings, `remaining_iff` restricts the comparison to the [changed inputs][defs], with equivalence in both directions. `changed_iff` uses validity of the original producer to identify a newly visible name and the absence of any unbound outcome. |
| Can the producer contract itself be restricted? | [`core_iff`, `core_premises`, `core_test`][core] also discard producer inputs with no compatible caller frame or no live name. Preserve the three transported typings at their original grades. |
| Unrestricted base S2 | **Open.** [`failure`, `reduce`, `weakening_iff`][reduction] reduce failure at any judgment to a failing comparison with an inhabited restricted input. **Every** producer input there now has a compatible frame and leaves one private name live on every run. |

The two terms of the reduced comparison use the same producer and
continuation as before. The specification statement’s first exhale
mentions the smaller input. The added sort stays fixed when reducing
an [extracted obstruction](base-escape.md). Extraction itself may
change the sort and site. The [one-slot test](base-endpoints.md)
concerns arbitrary equations. No typing rules are excluded here,
including parallel inference, active invariance and both effect changes.
The proof supplies no congruence for equations inside a parallel thread.

## S7 used in the repair

Changing the exhale in a program requires an equation. Take families
`V ⊨ X`, with `X` determinate. Assume the input entails
`V(v) ∗ ⊤` and **at most one heap** satisfies `V(v)` per environment.
For the pinned `exhaleWeaken` rule the [head induction][exhale] gives

* `tighten` from exhaling `X` to exhaling `V`, in the original mode.
* `loosen` from `V` to `X`, in partial mode.

Both recover the whole grade and the equation. Determinacy and heap
cancellation recover the same footprint under a frame. Exactness
factors each intermediate input as `V(v) ∗ F` to reconstruct an
effect transfer. The paired total refill needs room after removal.
Tightening inherits that premise. Loosening here uses separate
partial exhale and inhale rules. No general necessity of exactness
or total reverse theorem is claimed.

## An inhabited example

The [producer][test] returns zero for a left flag. For a right flag it
uses the [coarse observation](base-coarse-observe.md) and returns a
private pointer. Both branches admit the empty heap. The [caller][caller]
allows the empty frame only on the left. The original proof ends in
replacement. [Specializing to the right][rejected] excludes **every**
typing at the strengthened producer exit and **every** final replacement
after adding an address. Nevertheless `Test.recovers` preserves the
equation under arbitrary substitutions, with the producer code unchanged.

```lean
import Silmaril.SSA.BasePreservation.CallDomain.Test.Thms

open SSA SSA.Ref SSA.BaseStructure SSA.BasePreservation
open SSA.BasePreservation.Escape (Addr Proven)

example :
    let s := CallDomain.Test.site ℕ
    let j := wk Addr s.equation
    Live.Exposes s (Subst.ofRen (Ren.wk (A := Addr))) ∧ Proven j ∧
      ¬ Step (SSA.Std.specs ℕ) (HeapTypicality.effects ℕ) Proven .replace j :=
  ⟨CallDomain.Test.exposes, CallDomain.Test.weaken Addr, CallDomain.Test.no_last⟩

#check CallDomain.Test.inhabited (0 : ℕ)
#check CallDomain.localize
#check CallDomain.core_test
#check CallDomain.weakening_iff (N := ℕ)
```

```sh
mod=Silmaril.SSA.BasePreservation.CallDomain.Test.Thms
lake build --wfail +$mod
lake env leanchecker --fresh $mod
```

[defs]: ../../../../../Silmaril/SSA/BasePreservation/CallDomain/Defs.lean
[api]: ../../../../../Silmaril/SSA/BasePreservation/CallDomain/Thms.lean
[test]: ../../../../../Silmaril/SSA/BasePreservation/CallDomain/Test/Thms.lean
[exhale]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/CallDomain/Exhale.lean
[restrict]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/CallDomain/Restrict.lean
[core]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/CallDomain/Core.lean
[reduction]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/CallDomain/Reduction.lean
[caller]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/CallDomain/Caller.lean
[rejected]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/CallDomain/Rejected.lean
