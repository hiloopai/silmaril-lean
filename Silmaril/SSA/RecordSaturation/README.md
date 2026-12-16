# Testing the base equations for label records

[**Neel Krishnaswami**](../../../NOTICES/KrishnaswamiSSA/README.md) wrote
*ssa-v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
These are new Silmaril proofs about his [123-rule sequential
calculus](../Krishnaswami/Ref/Sound/Defs.lean). The port, action
contracts and inference rules are unchanged.

**The unrestricted meet and existential rules are still open.** For
the standard heap, it now suffices to settle existential hiding at
one arrow with one unrestricted exit and a witness of a base sort.
This reduction works in both directions. For the loop-free real
heap language of typed C2, both final equations are derivable.

## What the source asks for

In `notes/lab-assertions.md` §§4.1, 4.11 and
`notes/lab-assertions-theory.md` §1.9, each label equation includes
partial typings of both endpoints. Write `L ⊢ t = u : M` for this
[typed equation](../BaseRuleRepair/Records/Defs.lean). The entry grades
in the two typings are unconstrained. The record `L` describes the
exits available to the terms.

* Given the equation at `M` and at `U`, derive it at `M.meet U`.
  Entry assertions combine by **union**.
* Given `L.wk ⊢ t.wk = u.wk : B` in a witness context, derive
  `L ⊢ t = u : B.ex`. The witness is absent from both terms and
  the exit record. Hiding takes a union over its possible values
  separately at each entry.

Both conclusion typings follow by primitive rules. Both
[semantic equations](../RuleCorrespondence/Labels.lean) follow by
pointwise reasoning. The missing step in
`notes/lab-assertions-proof.md` §1.9 is moving an **equation**
to the context of a new argument. Replacement may require a private
name to avoid this larger environment. There is a
[failed jump with a different valid allocation contract](../BaseRuleRepair/Binder/Thms.lean).
It does not refute either final rule.

## An exact test under the five standard contracts

All names here are in `SSA.RecordSaturation`. The
[test propositions](Single/Defs.lean) use `Std.specs` with its empty
region axiom table and `HeapTypicality.effects`.

| [Theorem](Single/Thms.lean) | What a failure would imply, and conversely |
| --- | --- |
| `ex_failure_iff` | At fixed context and witness sort, a failed existential rule is equivalent to `SingleFailure`. |
| `meet_failure_iff` | At fixed context, a failed meet is equivalent to `SingleFailure` with witness `unit + unit`. |
| `base_failure_iff` | Over all contexts, any failed existential rule is equivalent to a failure of the single test for a location, stored value, thread id or lock. |

To run the mathematical test, fix two arbitrary label terms with a
single entry and a single exit. The exit accepts every heap and has
identity effect. For each environment, witness and argument, the
entry accepts all extensions by a disjoint frame of any heap it
accepts. Look for a derivation **with** the witness and a proof of
nonderivability **after hiding** it. The premise equation implies its
two typings by [presupposition](../BasePreservation/Endpoints/Thms.lean).
Existential typing supplies the other two. This is a reduction of a
derivability question, with no decision procedure or bound on proof
size. In particular, failure to replay a particular replacement
inference does not satisfy the test.

### Why the test suffices

1. [`change_exits`](Thms.lean) reuses an equation at any stoup
   admitting both endpoints at the same entry. For each client
   `t`, form `fix stoup (let k = fst stoup in t)`. This block
   makes no recursive call. In the [simulation square](../../Proofs/SSA/RecordSaturation/Exits.lean)
   the common exits accept everything. The identity mediator is
   total and deterministic. The two loop typings at the desired
   exits come from the supplied typings. Fix β, projection β and
   stoup β remove the loops. Substitution into the client itself
   is only by the identity.
2. Frame each equation with true. The domains are now upward
   closed. Restriction back to the old inputs and `change_exits`
   reflect the proof. Frame closure distributes over both unions.
   [`saturated_iff`, `meet_iff` and `ex_iff`](Thms.lean) work in
   **every** model with arbitrary specs and effects. They use no
   substitution law, validity assumption or test on replacement.
3. [`single_iff`](Single/Thms.lean) uses the
   [typed C2 dispatch retraction](../TypedCompleteness/Thms.lean).
   A stoup let passes the exit index and payload as one sum value.
   The client remains intact even in the reverse substitution.
   Projection congruence and record η reduce the remaining entry
   tree to its arrows. The [binary witness equivalence](../RecordObstruction/Thms.lean)
   connects this existential test to meet.
4. For a sum witness, specialize to each injection, hide each
   payload and take a meet. For a product, split the witness into
   two variables and hide one at a time. Both substitutions
   preserve support. The product proof may extend the context.
   [Numeric tags](../../Proofs/SSA/RecordSaturation/Numerals.lean)
   implement the meet using just the stored-value test. A stored
   value can contain names, but zero and one have empty support.
   [Input-local substitution](../BasePreservation/AddressTest/Thms.lean)
   applies on just those inputs. Thus the four base sorts suffice
   without any separate assumption about sums or meet.

### Which inputs still matter?

At one entry let `P(γ,y,x)` be the set of heaps for environment
`γ`, witness `y` and argument `x`. Form two sets for each `γ,x`.

* `H` is the union over all witnesses.
* `V` is the union over witnesses for which every name of `x`
  occurs in `γ` or `y`.

[`residual_iff`](Names/Thms.lean) discards the entire pair `γ,x`
if `H ⊆ V ∗ ⊤`. Otherwise it keeps **all** of `H`. Derivability
on the retained pairs is necessary and sufficient. On `V`,
insert the argument behind the witness and restrict the lifted
label equation to environments satisfying the support test. Apply
it to the argument, hide the witness with region `exEq`, then use
arrow η. Framing and changing exits give the equation on
`H ∩ (V ∗ ⊤)`. On each pair this set and the retained domain are
comparable and cover `H`, so the
[observable meet rule](../BaseRecordEquality/Meet/Thms.lean)
combines the proofs. Splitting instead on individual heaps would
require a selector that need not exist.

## Where semantic completeness works

[`bare_iff`](Heap/Thms.lean) proves the label version of
[typed C2](../TypedCompleteness/Complete/Thms.lean). For two typed
real, loop-free labels using read, write, allocation and free, it
suffices to compare nominal outcomes on the admitted **owned heaps**
alone. The test is also necessary. At an arrow,
[regularize](../BasePreservation/Tightening/Thms.lean) and weaken
only the endpoint **typings**. Reconstruct the jump equation by C2
and then the label equation by η. `heap_meet` and `heap_ex` use
soundness and the semantic record laws. The input proofs may use
every rule. There is no bound on heap size, allocations, record
depth or surviving private names.

[`pure_complete`](Pure/Thms.lean) extends
[nested pure flowchart completeness](../AssertionFlowcharts/Nested/Thms.lean)
to any refined stoup admitting both endpoints, under `PureEffects`.
This allows pure loops. The [all-partial reading of C3](../AssertionFlowcharts/Nested/README.md)
requires safety in every interpretation, including one where every
action faults. It cannot reconstruct equations for arbitrary
reachable actions in a fixed model. Neither detour covers the full
`RTm` language with effectful loops, ghost operations and parallel
composition.

## Reproduce

[Examples.lean](Examples.lean) imports the public headers. Save the
following additional examples as `Client.lean`. The last example
shows that the residual domain can be inhabited. It makes no claim
of nonderivability.

```lean
import Silmaril.SSA.RecordSaturation.Heap.Thms
import Silmaril.SSA.RecordSaturation.Pure.Thms
import Silmaril.SSA.RecordSaturation.Names.Thms
import Silmaril.SSA.TypedCompleteness.Complete.Thms
import Silmaril.SSA.BasePreservation.Endpoints.Thms

open SSA SSA.Std Ref Nom BaseRuleRepair RecordSaturation HeapTypicality
open Silmaril.SSA.AssertionCompleteness (realize fragment)
open TypedCompleteness.Complete (nodeFirst headFirst linked)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
private abbrev Loc : sig.Ty := .base .loc
private abbrev node : Lbl sig Γ (.arr Loc) (.arr Loc) := .lam nodeFirst
private abbrev head : Lbl sig Γ (.arr Loc) (.arr Loc) := .lam headFirst

-- Two different orders of allocation and initialization.
example (P Q : Assn (model N) (Loc :: Γ)) :
    Der (specs N) (effects N)
      (.eqLab (exits (model N) Γ (.arr Loc)) (realize (model N) node)
        (realize (model N) head) (.arr Loc (P.or Q) .none)) := by
  let L := exits (model N) Γ (.arr Loc)
  have premise (R : Assn (model N) (Loc :: Γ)) :
      TypedEquation (specs N) (effects N) L (realize (model N) node)
        (realize (model N) head) (.arr Loc R .none) := by
    have e : Der (specs N) (effects N)
        (.eqLab L (realize (model N) node) (realize (model N) head) (.arr Loc R .none)) :=
      .congLam (linked R)
    obtain ⟨a, b⟩ := BasePreservation.Endpoints.label (fun _ _ _ _ h => h) e
    exact ⟨a, b, e⟩
  have eq := heap_meet (by simp [Straight, nodeFirst, fragment])
    (by simp [Straight, headFirst, fragment]) (premise P) (premise Q)
  exact eq.equation.effEqLab rfl rfl

-- No restriction on the labels. Any argument can also serve as witness.
example {A : sig.Ty} {L : LTyR (model N) Γ l} {t u : RTm (model N) Γ l (.lab (.arr A))}
    {P : Assn (model N) (A :: A :: Γ)}
    (diagonal : ∀ γ x y, P.sat ((γ, y), x) ⊆ P.sat ((γ, x), x))
    (d : TypedEquation (specs N) (effects N) L.wk t.wk u.wk (.arr A P .none)) :
    TypedEquation (specs N) (effects N) L t u (.arr A (hidden P) .none) := by
  apply ex_of_visible d
  rintro ⟨γ, x⟩ w ⟨y, hw⟩
  have hx : supp (𝔸 := N) x ⊆ supp (γ, x) := by rw [supp_prod]; exact Finset.subset_union_right
  exact ⟨w, SepAlg.emp, ⟨x, diagonal γ x y hw, hx⟩, trivial, SepAlg.join_emp w⟩

-- A binary witness cannot supply even one address to an empty environment.
example (a : ℕ) :
    SepAlg.emp ∈ (residual (.top : Assn (model ℕ) [Loc, RecordObstruction.Bit])).sat ((), a) := by
  refine ⟨⟨.inl (), trivial⟩, fun h => ?_⟩
  obtain ⟨_, _, ⟨y, _, hy⟩, _, _⟩ := h (a := SepAlg.emp) ⟨.inl (), trivial⟩
  have vy : supp (𝔸 := ℕ) y = ∅ := by
    cases y with
    | inl x => exact (Res.supp_inl x).trans (supp_punit x)
    | inr x => exact (Res.supp_inr x).trans (supp_punit x)
  change supp (𝔸 := ℕ) a ⊆ supp ((), y) at hy
  rw [supp_name, supp_prod, supp_punit, vy, Finset.empty_union] at hy
  exact Finset.notMem_empty a (hy (Finset.mem_singleton_self a))

#print axioms change_exits
#print axioms base_failure_iff
#print axioms residual_iff
#print axioms heap_ex
#print axioms pure_complete
```

```sh
m=Silmaril.SSA.RecordSaturation.Examples
lake build --wfail +$m
lake env lean -DwarningAsError=true Client.lean
make check CHECK_TARGETS=+$m
lake env leanchecker --fresh $m
```
