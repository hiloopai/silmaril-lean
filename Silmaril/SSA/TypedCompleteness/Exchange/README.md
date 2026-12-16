# Neel Krishnaswami’s SSA — exchange of retained allocations

**Neel Krishnaswami** wrote *ssa-v2*, including the nominal heap,
replacement rules and completeness conjecture C2. See the
[permission and attribution notice](../../../../NOTICES/KrishnaswamiSSA/README.md)
for revision `80df7eaef18731316a51ccf036a32b6eb662b033`. The proofs
here are new Silmaril work. They use the unchanged sequential rule
table in the pinned port.

## Result

Allocate cells initialized by two pure values in the ambient context.
Continue with any number of further allocations and a pure return.
The continuation can use both addresses and all later ones. All cells
remain allocated. **If both orders type at the requested contract,
the original rules derive their equation there.** Reverse the two
arguments of the continuation when reversing the two actions.

The [API](Thms.lean) is in `SSA.TypedCompleteness.Exchange`.

* [`first` and `second`](Defs.lean) construct the two real programs.
* `permissive` works on any owned input with a universal exit
  assertion. `swap` accepts the two partial typings with possibly
  different grades. No semantic equation is a premise.
* `swap_iff` gives an exact criterion even without supplied typings.
  Each order must pass the [adaptive exclusion test](../Chains/README.md).
  Neither a uniform heap-size bound nor a one-live-name bound is needed.
* `two_cells` recovers the [two-cell vector example](../../VectorTypicality/Examples/Defs.lean)
  at its original post. This is a derivation in `Std.specs`, which has
  **no region axioms**, and `HeapTypicality.effects`. It uses only the
  earlier example definitions. The post records both contents and
  the address of the cell with the first logical role.

## Why one-name replacement suffices

In `notes/lab-assertions.md` §§4.10 and 6.4, replacement and C2
concern the difference between describing a result and deriving an
equation. A functional specification with one hidden name cannot
represent a result with two live private names. That limitation on a
**single** normal form does not prevent an equational proof.

| Pinned source | New proof |
| --- | --- |
| `lean/SSA/Ref/{Replace,Sound}.lean` | [Replace](../../../Proofs/SSA/TypedCompleteness/Exchange/Replace.lean) each prefix separately, before the given continuation. [Erase an empty exhale](../../../Proofs/SSA/TypedCompleteness/Exchange/Empty.lean) by comparing it with a pure jump via the same replacement. |
| `lean/SSA/Std/Specs.lean` | [Expand](../../../Proofs/SSA/TypedCompleteness/Exchange/Allocate.lean) allocation into a fresh name and an inhale whose witness equals that name and whose fragment is the specified singleton. |
| `lean/SSA/Ref/GhostComm.lean` | [Move](../../../Proofs/SSA/TypedCompleteness/Exchange/Gather.lean) the two name binders before the inhales. Use `newCommInhale`, `inhaleInhale` and `newCommNew`. Keep the continuation arguments aligned. |
| `lean/SSA/Ref/Sim.lean` | [Restore](../Permissive/README.md) the contract from the two real typings by the one-round simulation and sequential S8. |

The two initializers are independent of these two cells. The general
typed C2 question permits other actions and control flow. This proof
settles the exchange equation, without asserting that the entire vector
rule is admissible.

## Reproduce

```sh
lake build --wfail +Silmaril.SSA.TypedCompleteness.Exchange.Thms
make check CHECK_TARGETS='+Silmaril.SSA.TypedCompleteness.Exchange.Thms'
```

Save as `ExchangeClient.lean` and run
`lake env lean -DautoImplicit=false -DwarningAsError=true ExchangeClient.lean`.

```lean
module
import Silmaril.SSA.TypedCompleteness.Exchange.Thms

open SSA SSA.Ref SSA.Std SSA.HeapTypicality SSA.TypedCompleteness
open SSA.VectorTypicality (cells two)
open Silmaril.SSA.AssertionCompleteness (realize)

-- Keep both cells and return the address of the one initialized to 3.
example : Der (specs ℕ) (effects ℕ)
    (.eqReg (.arr (.base SBase.loc : sig.Ty) ((cells 3 8).hidden 2) .one)
      (realize (model ℕ) (two 3 8 false)) (realize (model ℕ) (two 8 3 true)) .emp) :=
  Exchange.two_cells 3 8 .one

-- Keep three allocated cells. The third points to the first logical cell.
example {Γ : Ctx sig} (v z : Tm sig .pure Γ (.base .val)) (P : Assn (model ℕ) Γ) :
    let t : Reg sig (.base .loc :: .base .loc :: Γ) (.arr (.base .loc)) :=
      .op .alloc (.pop (S := sig) .ptr (.var (.s .z))) (.app .stoup (.var .z))
    Der (specs ℕ) (effects ℕ) (.eqReg (.arr _ .top .one)
      (realize (model ℕ) (Exchange.first v z t)) (realize (model ℕ) (Exchange.second v z t)) P) :=
  Exchange.permissive v z (.alloc _ (.ret _))

#print axioms SSA.TypedCompleteness.Exchange.swap_iff
#print axioms SSA.TypedCompleteness.Exchange.two_cells
```
