# Record equations for returning recursive heap programs

[**Neel Krishnaswami**](../../../NOTICES/KrishnaswamiSSA/README.md) designed
the calculus in *ssa-v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
Compare `notes/lab-assertions.md` §§4.1, 4.11 and §1.9 of
`notes/lab-assertions-theory.md` and `notes/lab-assertions-proof.md`.
These new Silmaril proofs extend [typed C2 at records](../RecordSaturation/README.md#where-semantic-completeness-works)
to recursive heap code. They leave the calculus and its five contracts unchanged.

**Meet and existential hiding are derivable at both original endpoints**
when those endpoints are real heap programs and one has a returning
run on each enabled input. The source equations may have arbitrary
derivations. In particular, an intermediate term need not satisfy any
syntax, termination or name-support test.

## Which programs and which inputs?

Use `Std.specs N` (including its empty equation table) and
`HeapTypicality.effects N`, with infinite, decidable names.
[HeapProgram](Defs.lean) allows read, write, allocation and free, pure
terms, case, jumps, label records, stoup bindings and arbitrarily nested
fixpoints. Use `realize` to view the two ordinary λ_lab terms as refined
terms. Entry and exit refinements and their grades are arbitrary.

For `ReturnsOn t M`, fix an environment and an entry, including its
argument. If any heap satisfies that entry of `M`, **one** such heap
must admit **one** finite run of `t` to an exit. No run is required on
empty domains. [`returns_of_total`](Thms.lean) supplies the test from
total typing. The other program needs only partial typing. To use
the test on the right, reverse the input and output equations.

The [public theorems](Thms.lean) are in `SSA.ReturningRecords`.

| Theorem | Conclusion |
| --- | --- |
| `meet` | Given the two [typed equations](../BaseRuleRepair/Records/Defs.lean) at `M` and `Y`, derive one at `M.meet Y`. Test for a run on the union. |
| `ex` | Given the typed equation at `B` between weakened terms with weakened exits, derive one at `B.ex`. Test for a run after hiding. |
| `region_iff`, `label_iff` | Given both partial typings and the run test, a base equation is equivalent to equality of nominal outcomes on every admitted owned heap. |
| `substitute_reg`, `substitute_lab` | Transport the equation by any pure substitution, including weakening by a variable carrying unsupported names. The run test is on the original inputs. |
| `normalize` | From a single exit, derive an ordinary λ_lab equation to loop-free heap code after any symbolic substitution exposing the same sum tags. |

In `meet` and `ex`, the result contains two partial typings with no
effect promises and a `Der` proof of `Judg.eqLab` at the requested record
and exits. Neither rule needs a heap selector, visible witness or
bound on how many fresh addresses escape.

## How the proof avoids weakening a chain of equations

1. [Extract a finite path](../../Proofs/SSA/ReturningRecords/Paths.lean)
   from an exit. Decompose each recursive call into finitely many rounds,
   including silent jumps. [Unfold along that path](../../Proofs/SSA/ReturningRecords/Normalize.lean)
   with fix β and ordinary congruence. The standard pure primitives and
   the four heap instructions return no sum tags. Each heap result stays
   a bound variable, so the proof never substitutes a concrete address.
2. [Split each input value](../../Proofs/SSA/ReturningRecords/Shapes.lean)
   by its finitely many possible sum tags, including tags inside products.
   A fresh payload variable represents all data at that tag. On the graph
   equating the rebuilt value with the original, [reverse β and rewrite](../BasePreservation/ValueExpansion/Thms.lean)
   give both specialized typings. Only typing proofs need weakening here.
3. On each inhabited piece, soundness and agreement on outcomes transfer
   an exit to the second program. [Compare](../../Proofs/SSA/ReturningRecords/Compare.lean)
   the two loop-free representatives by [typed C2](../TypedCompleteness/Complete/Thms.lean)
   at the given exits. [Hide the payload](../../Proofs/SSA/ReturningRecords/Cuts.lean)
   by region `exEq`, then join the pieces by `orEq`. For labels,
   [apply arrow and record η](../../Proofs/SSA/ReturningRecords/Records.lean).
   The input equation proofs supply agreement by soundness. None of
   their transitivity intermediates has to survive the new binder.

**The unrestricted §1.9 claim remains open here.** Neither endpoint may
use scheduler choice, ghost operations or parallel composition. A domain
where neither program has a returning run for some enabled input is
outside the theorem. No general cut elimination, decision procedure or
result for other action contracts is asserted.

## Public client

The [two-block example](Example/Defs.lean) sends a freshly allocated
address through a recursive jump before returning it. The [proof](../../Proofs/SSA/ReturningRecords/Example.lean)
obtains the run test from the direct allocator and checks the loop
using only the partial fix rule. Save this client as `Client.lean`.

```lean
import Silmaril.SSA.ReturningRecords.Example.Thms

open SSA SSA.Ref SSA.Std SSA.HeapTypicality SSA.BaseRuleRepair
open SSA.ReturningRecords SSA.ReturningRecords.Example
open Silmaril.SSA.AssertionCompleteness (realize)

variable {Γ : Ctx sig}
local notation "I" => model ℕ

-- A recursive jump passes a freshly allocated address to a second block.
-- The two entry assertions can depend on the heap and need no selector.
example (P Q : Assn I (Loc :: Γ)) :
    TypedEquation (specs ℕ) (effects ℕ) (.arr Loc .top .none)
      (realize I loop) (realize I direct) ((LTyR.arr Loc P .none).meet (.arr Loc Q .none)) :=
  ReturningRecords.meet is_heap.1 is_heap.2 (returning (P.or Q)) (equation P) (equation Q)

-- A witness of any sort may own names. The exit and both terms omit it.
example {A : sig.Ty} {L : LTyR I Γ K} (B : LTyR I (A :: Γ) K)
    (d : TypedEquation (specs ℕ) (effects ℕ) L.wk (realize I loop).wk (realize I direct).wk B) :
    TypedEquation (specs ℕ) (effects ℕ) L (realize I loop) (realize I direct) B.ex := by
  refine ReturningRecords.ex is_heap.1 is_heap.2 ?_ d
  cases B.ex with
  | arr _ P _ => exact returning P

#print axioms ReturningRecords.meet
#print axioms ReturningRecords.ex
#print axioms ReturningRecords.substitute_lab
```

```sh
m=Silmaril.SSA.ReturningRecords.Example.Thms
lake build --wfail "+$m"
lake env lean -DwarningAsError=true Client.lean
lake env leanchecker --fresh "$m"
make check CHECK_TARGETS="+$m"
```
