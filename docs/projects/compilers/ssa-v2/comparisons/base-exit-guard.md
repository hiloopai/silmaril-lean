# Base S2 · Recover effects at a restricted exit

**Neel Krishnaswami**, *ssa-v2*, [notice][notice], revision
`80df7eaef18731316a51ccf036a32b6eb662b033`.
Compare `notes/lab-assertions.md` §§4.10, 6.1 and
`notes/lab-assertions-{theory,proof}.md` §1.3. The proofs below are new.

**At distinguishable exits, totality alone suffices to reapply
replacement.** Assume the three ordinary premises have transported.
The producer needs a total typing at the new fresh exit but can
initially have **no** effect guarantees there.

| Question | [API in `SSA.BasePreservation.ExitGuard`][api] |
| --- | --- |
| Can two typings be combined? | [`region`, `label`][grades] take the mode from the restricted typing and the effects from the broader one. The code, input assertions and exit effects stay fixed. |
| Which exit restrictions work? | [`Restricts`, `Separates`][defs] check every exit. `separates_pure` covers any test on the environment and the argument. `returned` applies to one-name replacement when the private witness occurs in the result. |
| Can replacement stay last? | `last_iff` gives an equivalence for any simultaneous substitution, including adding an unused location. Only test the stronger exit at grade `Fx.none`. |
| What if the original code fails that test? | `alternative` allows equivalent total code at the stronger exit, again without a grade premise. [`ProducerTest.call`](base-producer-test.md) then handles every separately typed caller. |

## Why a partial label suffices

At a fixed argument and environment, no accepted footprint and rejected
footprint may both be parts of one heap. Hence a functional observation
can return a tag. The [auxiliary label][adapter] forwards accepted
arguments unchanged and loops on rejected ones. The original rules
derive both its partial typing on the whole domain and its equality to
the stoup on the restricted domain. Stoup binding and β give a partial
comparison carrying the broader grade. The equality-based effect rule
keeps the **independently proved** mode of the restricted term.
The label construction adapts [observable covers][cover].

These results allow all base rules and use `Std.specs` with the five
original contracts, the empty equation table, `HeapTypicality.effects`
and infinite decidable names. Two different singleton heaps can both
be parts of a larger heap. A witness found only in the owned heap need
not pass the separation test. Even with separation, the restricted
typing can fail, as the client shows. Neither failure alone refutes
[unrestricted weakening](base-producer-test.md).

## Public client

```lean
import Silmaril.SSA.BasePreservation.ExitGuard.Thms

open SSA SSA.Std SSA.Ref SSA.Nom SSA.BaseStructure SSA.BasePreservation
open Standard Escape

-- The new exit is distinguishable. The original inhale still cannot meet it.
example (m : Mode) (ε : Fx) :
    let Q := returnedName ℕ []
    let σ := Subst.ofRen (Ren.wk (Γ := []) (A := Addr))
    ExitGuard.Separates (freshExit (Q.substS σ.lift.lift)) ((freshExit Q).substS σ.lift) ∧
      ¬ Proven (.reg m (.arr Addr (freshExit (Q.substS σ.lift.lift)) .one)
        (ghostProducer ℕ []).wk .emp ε) := by
  intro Q σ
  refine ⟨ExitGuard.returned σ (Generation.Test.code ℕ).uniquePost ?_, ghost_no_fresh ℕ m ε⟩
  intro γ y a w _ hw
  have eq := hw.1
  change a = (model ℕ).val (.var .z) (γ, y) at eq
  rw [Model.val_var] at eq
  change a = y at eq
  subst a
  rw [supp_name]
  exact Finset.mem_singleton_self _

#check ExitGuard.region
#check ExitGuard.last_iff
#check ExitGuard.alternative
```

```sh
mod=Silmaril.SSA.BasePreservation.ExitGuard.Thms
lake build --wfail +$mod
lake env leanchecker --fresh $mod
make check CHECK_TARGETS="+$mod"
```

[notice]: ../../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../../Silmaril/SSA/BasePreservation/ExitGuard/Thms.lean
[defs]: ../../../../../Silmaril/SSA/BasePreservation/ExitGuard/Defs.lean
[adapter]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/ExitGuard/Adapter.lean
[grades]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/ExitGuard/Grades.lean
[cover]: ../../../../../Silmaril/SSA/BaseRecordEquality/Meet/Thms.lean
