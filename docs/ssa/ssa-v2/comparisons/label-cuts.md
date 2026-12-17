# Hiding a witness across label transitivity

[Neel Krishnaswami][notice] states the existential equation in *ssa-v2*,
`notes/lab-assertions.md` §4.11 and `lab-assertions-theory.md` §1.9.
The sketch in `lab-assertions-proof.md` §1.9 applies the equation to
a fresh argument. These new Silmaril proofs use the [original 123 rules][rules]
at `80df7eaef18731316a51ccf036a32b6eb662b033`.
They allow a body to **discard the argument's only address**.

**Unrestricted hiding remains open.** The results below derive the
final equation for chains of stoup or loop congruences. A separate
example rules out compressing such a chain to a single congruence
in general. The example satisfies the final equation.

## Which proof to use

In [`SSA.LabelCuts`][api], `Form.bind.apply t r` is `slet t r` and
`Form.loop.apply t r` is `fix t r`. The body `r` jumps to handler
`t` or, in a loop, back to the body. `Chain.link` takes a comparison
of the two handlers at a record `K` and of the two bodies with exits
`K` or `K.prod B`, respectively. `Chain.trans` joins any finite
number of links at the same entry `B` and outer exits. Each link
chooses its own `K`. Both operands at a cut may depend on the witness.

Only the **final endpoints and outer exits** must omit the witness.
Each theorem yields the original label equation at `B.ex`, with
the original programs and entry grades. No change to the law table,
argument sort or ghost syntax is needed.

| API | Conditions |
| --- | --- |
| `Chain.ex` | The two endpoint bodies are [pure control][pure]. On actual transfers to the handler the reply uses only names in the environment including the witness. No test on recursive calls. **Every rule** is allowed in both operand proofs. |
| `Chain.ex_record` | Same purity test. No test on names. Handler comparisons use [`Outer RecordRule`][record]. Body comparisons are unrestricted. |
| `ex_overlap`, `ex_ordered` | Two links. **No purity or support test.** The four comparisons use `Outer RecordRule`. After hiding, each input of the second interface admits some witness for both interfaces on the same heap. Inclusion of the second domain in the first before hiding suffices. Reverse the links for the opposite inclusion. |

`Outer RecordRule` follows label proofs through transitivity, record
operations and structural rules. It stops at **every typing and region
equation**, where replacement, effect transfer, loops and active
read-only invariance are unrestricted. Pure control allows nested
loops and divergence. The intermediate bodies in a chain can be
effectful. All theorems fix the [five contracts][contracts] for read,
write, allocation, free and scheduler choice, the empty region axiom
table, `HeapTypicality.effects` and infinitely many decidable names.

## Where to hide the witness

1. [Pure bodies][image]. Collect the first body's actual handler replies
   on admitted inputs, with the same owned heap. This equivariant family
   is a record. Framed agreement along the body chain puts its replies
   in **every** link's interface. Restrict the handler equations to
   this record and compose them while the witness is still in scope.
   [Hide][hide] using just the reply or the record proof. Reconstruct
   the body equation at the hidden record by pure flowchart completeness.
   On a recursive return, the first link's typing preserves `B` for
   the original witness.
2. [Effectful bodies][ordered]. For interfaces `K` then `J`, restrict
   the handler equations to their **intersection before hiding**.
   Overlap makes this cover `J.ex`. Separately, compare the bodies
   with the more permissive `K.ex` as handler interface. After hiding,
   first change the body at `K.ex`, then the handler at `J.ex`.
   The new middle term combines the original first handler with
   the original last body. It contains no witness.

## Why one common interface can fail

[`Observation.chain`][example] starts with a cell pointing to itself.
One body observes that it contains *some* pointer, reads it and frees
the cell. The other just reads and frees it. The first handler ignores
the reply and returns the cell's address as a pointer. The second is
the identity.

- `Observation.equation` compares the bodies with every pointer
  allowed, then the handlers at the precise self-pointer exit.
- `Observation.incompatible` proves that **any** partial typing of
  the first body forces an interface on which the handlers disagree.
  Specialize at unit. By [observation inversion][coarse] the interface
  must accept every pointer on the empty heap, including one different
  from the original address. The two pure returns there are distinct.
- `Observation.no_interface` excludes a pair of operand equations for
  every middle record and every choice of outer exits, even with all
  rules available.

Thus commuting a cut inside both operands can fail already **before**
witness elimination. Arbitrary changes of shape across cuts and
effectful bodies with uncovered interfaces still need another proof.
This counterexample decides neither [general record equation nor S2][open].
For the binary equation, see the [meet test on rooted heaps](rooted-meet.md).

## Run the examples

The [closed client][client] hides the key of a cell containing 0.
The address argument is independent of the key. Both middle operands
inspect the cell. One interface accepts 0 or 1, the other 0 or 2.
The result also follows directly for these programs. The test exercises
the derivation through the witness-dependent cut.

Save the following as `Client.lean` to use arbitrary handler proofs.

```lean
module
import Silmaril.SSA.LabelCuts.Observation.Thms

open SSA SSA.Ref SSA.Std SSA.Nom SSA.BasePreservation.Escape SSA.LabelCuts

private noncomputable abbrev I := model ℕ
private abbrev UnitExit : sig.LTy := .arr .unit
private abbrev dropAddr : RTm I [] UnitExit (.lab (.arr Addr)) :=
  .lam (.app .stoup .unit)

-- Input at an arbitrary address. The unit transfer discards that name.
-- Both middle terms live in the context of the logical location witness.
example {l : sig.LTy} {L : LTyR I [] l} {t u : RTm I [] l (.lab UnitExit)}
    {B : LTyR I [Addr] (.arr Addr)} {K J : LTyR I [Addr] UnitExit}
    {h : RTm I [Addr] l (.lab UnitExit)} {a : RTm I [Addr] UnitExit (.lab (.arr Addr))}
    (p : Proven (.eqLab L.wk t.wk h K)) (q : Proven (.eqLab L.wk h u.wk J))
    (d : Proven (.eqLab K dropAddr.wk a B)) (e : Proven (.eqLab J a dropAddr.wk B)) :
    Proven (.eqLab L (.slet t dropAddr) (.slet u dropAddr) B.ex) := by
  have c : Chain .bind Proven L.wk B t.wk dropAddr.wk u.wk dropAddr.wk :=
    .trans (.link p d) (.link q e)
  apply c.ex trivial trivial
  intro γ z _ _
  exact (supp_punit (𝔸 := ℕ) z) ▸ Finset.empty_subset _

-- A concrete effectful chain and the failure of single-interface compression.
#check Observation.equation ℕ
#check Observation.no_interface ℕ
#print axioms Chain.ex
#print axioms Chain.ex_record
#print axioms ex_overlap
#print axioms Observation.no_interface
```

```sh
m=Silmaril.SSA.LabelCuts.Observation.Thms
lake build --wfail "+$m"
lake env lean -DwarningAsError=true -DautoImplicit=false Client.lean
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/label-cuts/Hide.lean
lake env leanchecker --fresh "$m"
make check CHECK_TARGETS="+$m"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[rules]: ../../../../Silmaril/SSA/Krishnaswami/Ref/Sound/Defs.lean
[contracts]: ../../../../Silmaril/SSA/Krishnaswami/Std/Specs/Defs.lean
[api]: ../../../../Silmaril/SSA/LabelCuts/Thms.lean
[pure]: ../../../../Silmaril/SSA/AssertionFlowcharts/Nested/Defs.lean
[record]: ../../../../Silmaril/SSA/RecordDerivations/README.md
[image]: ../../../../Silmaril/Proofs/SSA/LabelCuts/Image.lean
[hide]: ../../../../Silmaril/Proofs/SSA/LabelCuts/Hide.lean
[ordered]: ../../../../Silmaril/Proofs/SSA/LabelCuts/Ordered.lean
[example]: ../../../../Silmaril/SSA/LabelCuts/Observation/Thms.lean
[coarse]: base-coarse-observe.md
[open]: ../current.md#remaining-proof-questions
[client]: ../../../../tests/ssa/label-cuts/Hide.lean
