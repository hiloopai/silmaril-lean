# Record equations for SSA clients that forget input data

[**Neel Krishnaswami**][notice] designed the base calculus in *ssa-v2*,
revision `80df7eaef18731316a51ccf036a32b6eb662b033`. These are new proofs
about `notes/lab-assertions.md` §§4.1, 4.11 and
`notes/lab-assertions-{theory,proof}.md` §1.9.

**Both label equations follow for clients sharing a suitable entry map.**
The map can lose private names. The premise proofs can use all
[123 base rules][rules], including different cuts through allocating
loops and witness-dependent intermediates. Use the unchanged [five
standard contracts][specs], empty region axiom table and
`HeapTypicality.effects N`, with infinite, decidable names.

## Which input must be recovered?

Write a client as `.slet t f`. The caller enters `f` at record `M`.
When `f` jumps, the handler `t` receives an input at record `K`.
To compare this client to `.slet u f`, a **section** starts at `K`,
runs a probe `g` back to `M`, then runs `f`. The round trip must
equal the bare stoup at **K**. The probe need never reproduce the
original caller's input at **M**.

| [API in `SSA.RecordEntailment`][api] | What to supply besides the original equation(s) | What follows |
| --- | --- | --- |
| `HasSection.reflect` | [Two partial typings and the round trip][defs] at the bare stoup | Equation between the handlers at `K`, with the original exits |
| `meet` | A section for each premise, with the same `f`. Check [`MeetEntries`][staged] only on the two handler records. | Equation at `M.meet U` for the original clients |
| `ex` | A section for `f.wk` in the witness context. Check [`ExEntries`][staged] only on the handler record. | Equation for the unshifted clients at `R.ex` |
| `meet_constant`, `ex_constant` | A representative for each premise at the unit view | Original single-arrow equation for `.lam r.wk` and `.lam s.wk` |

Meet unions admitted heaps at each entry. Hiding unions over values
of a witness absent from the clients and their exits. Different
probes can serve the two sides of meet. For hiding, the probe can
use the witness. No section at the union or after hiding is needed.
The record theorems keep the prescribed grades. At one arrow, `EqAt`
omits the entry grade, which `Der.effEqLab` can restore.

### Constructing a section from a view

An equivariant function `v.get γ x = b` describes the data passed to
the handler. `v.image P` collects the heaps allowed by **any** input
`x` with this view. `v.Representatives P` asks, for each `γ,b`, for
one `x` that works on **all** those heaps and gives `b` whenever
there is such a heap. For an empty fiber only existence of an `x`
is required. An inhabited argument sort and at most one heap per
image fiber suffice by `representatives_of_exact`. An arbitrary
number of heaps can work too, as in the cell example below.

Use `View.hasSection` for the [functional observation][observe] of
the view, or `View.pureSection` for a pure jump computing it on
admitted inputs. The [probe][probe] offers **all** valid representatives
by inhaling an empty footprint. The offer is equivariant even when
no equivariant function picks a representative. Exhaling that same
empty footprint leaves the input intact. At the known handler argument
the observation law, β, inhale–exhale cancellation and η derive the
round trip. For observed clients use `View.meet` or `View.ex`.

### Why arbitrary premise derivations suffice

1. [Split][split] any typing of a label stoup let, retaining the exits
   and forgetting effect promises at the intermediate and entry records.
   Across meet the split interfaces can be combined. Across hiding an
   interface may depend on the witness before it is hidden.
2. [Recover the handler typing][sections]. By soundness the round trip
   at `K` returns every admitted input unchanged. That return must fit
   the interface inferred by the split. Subtyping now gives the handler
   typing at `K`. Apply [syntactic cancellation][cancel] to the **whole**
   premise equation. No semantic completeness principle is used.
3. Derive the handler equation on the joined or hidden domain by
   [entry exchange][exchange]. Visibility of the handler argument alone
   suffices. Reinstall `f` by stoup congruence.
4. For [inlined constant lambdas][constant], `reflect_constant` compares
   the **unshifted** regions at `P.ex`. Use region disjunction or
   existential elimination there. Rebuild each lambda only on the
   admitted inputs, using endpoint typings from the premise equations.
   This adapts [constant abstraction][abstraction] to domains that may
   depend on the ignored argument.

## Limits

For distinct contents in [the empty-context cell example][cells],
there is no identity-preserving branch selector. [Reversible
packing][packing] cannot turn that union into one handled by cell
exchange or selection. The clients below discard the incoming
location. A probe at unit can generate a different location.

The unrestricted record rules remain open. Arbitrary clients need
not share a map with sections and a tractable handler interface.
For example, retaining a private address as the view can leave
exactly the original domain test. There is no countermodel to either
final equation here. [S2 at one fresh address][s2] asks for an equation
of **shifted** regions. Reflecting at unit removes the argument and
does not prove S2. Even [rejection at a stronger fresh exit][rejection]
can coexist with a derivation of the shifted equation.

## Public client

Save as `Client.lean`.

```lean
module
import Silmaril.SSA.RecordEntailment.Thms
import Silmaril.SSA.RecordBasis.Example.Thms

open SSA SSA.Std Ref RecordBasis RecordEntailment
open RecordBasis.Example (Loc cell)

variable {l : sig.LTy} {L : LTyR (model ℕ) [] l}
  {r s : RTm (model ℕ) [] l .reg}

-- The proof chooses 0 only to establish existence. No address literal
-- appears in the clients or in the equivariant probe.
private theorem reps (n : ℕ) : (View.forget ℕ [] Loc).Representatives (cell n) :=
  fun _ _ => ⟨0, fun _ ⟨_, hw, e⟩ => ⟨hw, e⟩⟩

example {m n : ℕ} (d : EqAt L (.lam r.wk) (.lam s.wk) (cell m))
    (e : EqAt L (.lam r.wk) (.lam s.wk) (cell n)) :
    EqAt L (.lam r.wk) (.lam s.wk) ((cell m).or (cell n)) :=
  meet_constant (reps m) (reps n) d e

-- The cut may mention the hidden witness.
example {Y : sig.Ty} {P : Assn (model ℕ) [Y]}
    {t : RTm (model ℕ) [Y] l (.lab (.arr Loc))}
    (d : EqAt L.wk (RTm.lam (A := Loc) r.wk).wk t P.wk)
    (e : EqAt L.wk t (RTm.lam (A := Loc) s.wk).wk P.wk) :
    EqAt L (.lam r.wk) (.lam s.wk) (RecordSaturation.hidden (P.wk (A := Loc))) :=
  ex_constant (fun _ _ => ⟨0, fun _ ⟨_, hw, f⟩ => ⟨hw, f⟩⟩) (d.transLab e)

-- Nonconstant clients can branch on the tag and forget the location.
private abbrev Bit : sig.Ty := .sum .unit .unit
private abbrev Input : sig.Ty := .prod Loc Bit
private noncomputable def tag : RTm (model ℕ) [] (.arr Bit) (.lab (.arr Input)) :=
  .lam (.app .stoup (.letpair (.var .z) (.var .z)))

example {p q : RTm (model ℕ) [] l (.lab (.arr Bit))}
    {P Q : Assn (model ℕ) [Input]}
    (a : (View.second ℕ [] Loc Bit).Representatives P)
    (b : (View.second ℕ [] Loc Bit).Representatives Q)
    (d : EqAt L (.slet p tag) (.slet q tag) P)
    (e : EqAt L (.slet p tag) (.slet q tag) Q) :
    EqAt L (.slet p tag) (.slet q tag) (P.or Q) := by
  let v := View.second ℕ [] Loc Bit
  let y : Tm sig .pure [Input] Bit := .letpair (.var .z) (.var .z)
  have key : ∀ γ x, v.get γ x = (model ℕ).val y (γ, x) := by
    intro γ x
    unfold y
    rw [Model.val.eq_6, Model.val_var, Model.val_var]
    rfl
  have h := v.pureSection y (fun γ x _ => key γ x) a
  have g := v.pureSection y (fun γ x _ => key γ x) b
  have ok : EntryExchange.Staged (core (v.image P) (v.image Q)) :=
    .visible (fun δ _ _ => by
      change Nom.supp (𝔸 := ℕ) δ.2 ⊆ Nom.supp δ.1
      rw [supp_choice]
      exact Finset.empty_subset _)
  exact (RecordEntailment.meet h g ok d e).effEqLab rfl rfl

#print axioms SSA.RecordEntailment.meet
#print axioms SSA.RecordEntailment.ex
#print axioms SSA.RecordEntailment.View.hasSection
#print axioms SSA.RecordEntailment.meet_constant
#print axioms SSA.RecordEntailment.ex_constant
```

```sh
m=Silmaril.SSA.RecordEntailment.Thms
e=Silmaril.SSA.RecordBasis.Example.Thms
lake build --wfail "+$m" "+$e"
lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean
make check CHECK_TARGETS="+$m +$e"
lake env leanchecker --fresh "$m"
```

For the [transitive axiom audit][audit] import `Silmaril.SSA.RecordEntailment.Thms`
and include both `Silmaril.SSA.RecordEntailment` and
`Silmaril.Proofs.SSA.RecordEntailment` in the module filter.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[rules]: ../Krishnaswami/Ref/Sound/Defs.lean
[specs]: ../Krishnaswami/Std/Specs/Defs.lean
[api]: Thms.lean
[defs]: Defs.lean
[staged]: ../EntryExchange/Defs.lean
[observe]: ../../Proofs/SSA/RecordEntailment/Observe.lean
[probe]: ../../Proofs/SSA/RecordEntailment/Probe.lean
[split]: ../../Proofs/SSA/RecordEntailment/Split.lean
[sections]: ../../Proofs/SSA/RecordEntailment/Sections.lean
[constant]: ../../Proofs/SSA/RecordEntailment/Constant.lean
[cancel]: ../BaseRecordEquality/Meet/Thms.lean
[exchange]: ../EntryExchange/README.md
[abstraction]: ../BasePreservation/Abstraction/Thms.lean
[cells]: ../RecordBasis/Example/Thms.lean
[packing]: ../EntryRetractions/README.md
[s2]: ../../../docs/ssa/ssa-v2/comparisons/base-isolated-cell.md
[rejection]: ../BasePreservation/StagedObservation/Thms.lean
[audit]: ../../../docs/ssa/ssa-v2/checks.md#checking-a-silmaril-checkout
