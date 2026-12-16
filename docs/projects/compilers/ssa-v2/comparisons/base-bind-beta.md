# Base S7 · Introducing value binders

**Neel Krishnaswami**, *ssa-v2*, [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md),
revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
Compare `notes/lab-assertions.md` §§4.5 and 6.1 (S7),
`notes/lab-assertions-theory.md` §§1.8 and 8.3, and
`lean/SSA/Ref/{Beta,Sound}.lean`. These are new proofs about the base
rules with the five original `Std.specs`, empty equation table and
`HeapTypicality.effects`.

**You can give a variable a local alias, or introduce an unused
parameter, even when the only typing uses read-only invariance.**
In general choose a substitution σ into the larger context. Plugging
the actuals into σ must give the identity substitution. Form the
open body by applying σ to the whole original region, including its
ghost assertions. This restriction is sufficient. Merely recovering
the region by plugging the actuals into an arbitrary open body
[does not suffice](base-root-beta.md).

| Question | [Public API in `SSA.BasePreservation.BindBeta`][api] |
| --- | --- |
| Introduce let, jump to lambda, pair elimination or either injection case | [`Insert.expand`][single] returns the typing and equation. Either mode, same exit, input and grade. No typing of the impossible branch is needed. `Insert.step` recovers the root contraction. |
| Construct the substitutions | [`alias_section`, `selected`, `pair_section`][sections]. For an ignored parameter use `SubstAlg.wk_comp_cons`. |
| Rewrite the actual argument in the body | [`change_arg`][rewrite] derives the second typing and equation from the first. The two values need agree only where the input is inhabited. The section premise concerns the original argument. |
| Change both threads and the continuation through nested parallel nodes | [`ThroughPar.iff`, `reverse`][par] give typing in both directions and identical computation trees. `ThroughPar.rename` includes weakening beneath existential witnesses. |

## Why the new parameter is safe

[`graph`, `one`, `two`][graph] check the body where the parameter
equals the actual. There, evaluating the actuals recovers the
extended environment, so the old environment already contains every
visible name. Apply [local substitution](base-address-test.md) to
the **entire** proof. An empty frame restricted to enabled inputs
lets us restore the original exits. The derivation may use nested
replacement, both effect transfers, active invariants and parallel
typing. It need not admit unrestricted S2.

A parallel head forces partial mode and no effect promises on
inhabited inputs. The reverse contraction preserves the thread
predicate. The pass descends through parallel nodes only and gives
no composite syntactic equation. [Stoup expansion](base-invariant.md)
and [arbitrary value expansion](base-root-beta.md) still fail.

## Public client

```lean
import Silmaril.SSA.BasePreservation.BindBeta.Thms

open SSA SSA.Ref SSA.BaseStructure SSA.BasePreservation
open SSA.BasePreservation.Escape (Proven)
open BindBeta

-- Give a new name to the cell address in a proof that needs roInv.
example :
    let r := (Invariant.receiver ℕ (Γ := [])).ssubst (Invariant.dispose ℕ)
    let s := RTm.let_ (.var .z) (r.subst (aliasSubst .z))
    let P := Invariant.cell ℕ
    let L := Invariant.emptyExit ℕ
    Proven (.reg .tot L s P Fx.detNb) ∧ Proven (.eqReg L s r P) ∧
      ¬ On (SSA.Std.specs ℕ) (HeapTypicality.effects ℕ) Standard.NoInv (.reg .tot L r P Fx.detNb) := by
  intro r s P L
  have h : Insert r s := .let_ _ _ (alias_section .z)
  obtain ⟨t, e⟩ := h.expand Invariant.substituted
  exact ⟨t, e, Invariant.needs_invariance (Γ := []) ((), 0) .tot .detNb⟩

-- Pass a pure argument that the right thread ignores.
example {Γ : Ctx SSA.Std.sig} {A B C : SSA.Std.sig.Ty} {l : SSA.Std.sig.LTy}
    (x : RTm (SSA.Std.model ℕ) Γ (.arr A) .reg)
    (y : RTm (SSA.Std.model ℕ) Γ (.arr B) .reg) (v : Tm SSA.Std.sig .pure Γ C)
    (t : RTm (SSA.Std.model ℕ) (B :: A :: Γ) l .reg)
    {m : Mode} {L : LTyR (SSA.Std.model ℕ) Γ l} {P : Assn (SSA.Std.model ℕ) Γ} {ε : Fx} :
    Proven (.reg m L (.par x y t) P ε) ↔
      Proven (.reg m L (.par x (.app (.lam (y.subst Subst.wk)) v) t) P ε) :=
  (ThroughPar.par (.same x) (.insert (.arrow v _ (SubstAlg.wk_comp_cons _ v))) (.same t)).iff

#check change_arg
#check pair_section
```

```sh
mod=Silmaril.SSA.BasePreservation.BindBeta.Thms
lake build --wfail +$mod
lake env leanchecker --fresh $mod
make check CHECK_TARGETS="+$mod"
```

[api]: ../../../../../Silmaril/SSA/BasePreservation/BindBeta/Thms.lean
[single]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/BindBeta/Single.lean
[sections]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/BindBeta/Sections.lean
[rewrite]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/BindBeta/Rewrite.lean
[par]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/BindBeta/Parallel.lean
[graph]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/BindBeta/Graph.lean
