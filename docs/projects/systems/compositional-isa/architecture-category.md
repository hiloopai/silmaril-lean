# A category of architecture fragments

**Semantic and fixed-schema categories are implemented.** When can a target
instruction run on fewer registers? Whole-state agreement answers part of
the question. To track the declared operands too, start with one schema and
require each source footprint to fit inside the corresponding target footprint.

## What already has arrows?

[`Frag`][frag] and [`LayoutFrag`][layout] have Lean categories.
[`Arch M`][arch] has no category instance. `A.toLayoutFrag` and `A.toFrag`
are object assignments. The existing arrow

```text
A.schemaHom : LayoutFrag.toFrag.obj A.toLayoutFrag ⟶ A.toFrag
```

lives in `Frag M`. It uses identity instruction reindexing and the frame
`A.regs` that exposes the schema inside the whole state.

Fix a lawful outcome functor `M`. The [`SemanticArch M` category][category]
takes `Hom(A,B) = Hom(A.toFrag,B.toFrag)` and inherits identity and composition
from `Frag M`. Projection to `Frag M` is fully faithful by construction, since
it is the identity on each hom-set. An arrow need never mention either schema.
The [`ArchOver S M` category][category] also tracks footprints on a common
schema. The [laws][category-laws] and [RV64 examples][category-examples]
build with `lake build --wfail +Silmaril.Machine.ArchFragment.Category.Examples`.

## First construction on one schema

`Arch.over` exposes the schema as a parameter. Below, operations such as
`A.regs` abbreviate those on `A.toArch`. A [frame][frames] exposes part of a
state via `get` and writes it back via `put`. In `W.comp P`, read through `W`
first, then `P`. The operation `W.liftM` runs a step on the exposed part and
puts each result back.

For an arrow `f : A ⟶ B`, give the following data and laws.

| Component | Requirement |
| --- | --- |
| Instruction choice | `ρ : B.Inst → A.Inst`. Each target instruction selects one source instruction. |
| Whole-state frame | `W : RegisterFrame B.State A.State` with `W.comp A.regs = B.regs`. The register renaming is the identity. |
| Footprint inclusion | For every `j : B.Inst`, give `hⱼ : A.fp (ρ j) ≤ B.fp j`. |
| Local action | `B.localStep j = (Footprint.widen S.V hⱼ).liftM (A.localStep (ρ j))`. |

Frame equality includes **both** `get` and `put`. Agreement on reads alone
leaves open where an update goes. The local law compares steps already
transported from typed storage to `Footprint.Local` by the [schema API][schema].

### Why the laws compose

Identity uses the identity reindexing and frame, and reflexive inclusion.
For `f : A ⟶ B` followed by `g : B ⟶ C`, use `ρf ∘ ρg`, `Wg.comp Wf`,
and inclusion through `B.fp (ρg k)` for each `k : C.Inst`.
[`widen_refl` and `widen_trans`][widen] and the [frame lift laws][lifts]
give the local action of identity and composition. The frame squares paste by
associativity. Equality of arrows reduces to equality of reindexings and frames,
since inclusion and the laws are propositions.

To derive the two forgetful functors, write `P_A` and `P_B` for the
footprint frames at `ρ j` and `j`. By [`frame_comp_widen`][fp-laws],
`P_B.comp (Footprint.widen S.V hⱼ) = P_A`. Apply `comp_liftM` first to
these frames, then to the whole-state square. This gives

```text
B.toLayoutFrag.sem j = A.toLayoutFrag.sem (ρ j)
B.sem j              = W.liftM (A.sem (ρ j))
```

These equations supply the layout arrow `D f = ArchOver.toLayoutFrag.map f`
and the whole-state arrow `F f = ArchOver.toFrag.map f`.
[`ArchOver.schemaHom_naturality`][category-laws] gives

```text
LayoutFrag.toFrag.map (D f) ≫ B.schemaHom = A.schemaHom ≫ F f
```

Both sides reindex by `ρ`. Their frames agree by the whole-state square.
The proof reuses the lifting argument of [`Arch.sem_eq_widen`][arch-laws].

### Equal steps can have different footprints

Take two one-instruction architectures from the [RV64 definitions][rv],
with identity state frame. Let `A` contain `ADDI x0,x0,0` and `B` contain
`ADD x0,x1,x2`. Both register steps are identities because writes to `x0`
are discarded and the PC is unchanged. The semantic category allows both
directions. In the fixed-schema category, [`widenZero`][category-examples] widens the
identity on `∅` to the identity on `{x1,x2}`. The reverse inclusion fails.
The projection to `Frag M` is [faithful][category-laws]. The RV64 example
proves [`no_reverse` and `toFrag_not_full`][category-examples].

## Later extension to renamed cells

**Open.** Structural arrows between varying schemas still need a local frame
for each renamed footprint. Work in compatible layouts over a common `Name`,
`Kind` and value family `V`, transporting typed keys explicitly if necessary.
Choose an injective, kind-preserving [`Rename`][rename] from A's layout into
B's. Require the image of each source footprint to lie in the target footprint.
Let `R` be
the induced file frame and construct `Lⱼ` by restricting the renaming to
the two footprints, keeping extra target cells unchanged. Require

```text
W.comp A.regs = B.regs.comp R
P_B.comp Lⱼ   = R.comp P_A
B.localStep j = Lⱼ.liftM (A.localStep (ρ j))
```

The [layout laws][rename-laws] already give identity and composition for `R`.
Prove the second square and the corresponding laws for `Lⱼ` before repeating
the lifting argument. On [x86-64](arch-fragments.md#x86-64),
rename the canonical ZMM cell and transport its XMM/YMM views together.
The kind and update laws rule out treating overlapping views as independent cells.

This construction fixes `M`. Comparing RV64's `Id` to x86's `Except Fault`
requires an explicit outcome map or simulation. [Maurer machine morphisms][maurer]
map actions forward and preserve replies. A comparison with them must specify
how named actions, states and replies correspond.
[Block expansion](blocks-and-regions.md) changes the number of steps, and
[memory handlers](memory.md) determine how requests are answered. Neither
follows from a register renaming.

[frag]: ../../../../Silmaril/Machine/RegisterFragment/Defs.lean
[layout]: ../../../../Silmaril/Machine/RegisterLayout/Fragment/Defs.lean
[arch]: ../../../../Silmaril/Machine/ArchFragment/Arch/Defs.lean
[arch-laws]: ../../../../Silmaril/Machine/ArchFragment/Arch/Thms.lean
[category]: ../../../../Silmaril/Machine/ArchFragment/Category/Defs.lean
[category-laws]: ../../../../Silmaril/Machine/ArchFragment/Category/Thms.lean
[category-examples]: ../../../../Silmaril/Machine/ArchFragment/Category/Examples.lean
[schema]: ../../../../Silmaril/Machine/ArchFragment/Schema/Defs.lean
[frames]: ../../../../Silmaril/Machine/RegisterFrame/Defs.lean
[lifts]: ../../../../Silmaril/Machine/RegisterFrame/Thms.lean
[widen]: ../../../../Silmaril/Machine/RegisterLayout/Footprint/Defs.lean
[fp-laws]: ../../../../Silmaril/Machine/RegisterLayout/Footprint/Thms.lean
[rv]: ../../../../Silmaril/Machine/ArchFragment/RiscV/Defs.lean
[rename]: ../../../../Silmaril/Machine/RegisterLayout/Defs.lean
[rename-laws]: ../../../../Silmaril/Machine/RegisterLayout/Thms.lean
[maurer]: ../../../maurer-machines.md#execution-and-categories
