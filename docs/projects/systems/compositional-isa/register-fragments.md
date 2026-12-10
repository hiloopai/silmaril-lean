# Register fragments

ISA-neutral, register-only instruction semantics. A *fragment* is a set of instruction ids
and a register state, with each instruction's step on that state. Arrows reindex
instructions contravariantly and frame the registers of one fragment inside the state of
another. Nothing here models memory, a particular instruction set or a decoder.

Every module builds with `--wfail`. Nothing uses `sorry` or adds an axiom. The pinned audits
in [`Examples.lean`](../../../../Silmaril/Machine/RegisterFragment/Examples.lean) list at most
`propext`, `Classical.choice` and `Quot.sound`.

## Modules

| Header | Contents |
| --- | --- |
| [`Machine/RegisterFrame`](../../../../Silmaril/Machine/RegisterFrame/Defs.lean) | `RegisterFrame S R`: a split of a state into touched registers and an untouched rest; `ofEquiv`, the canonical `Untouched` part and `equiv : S ≃ R × Untouched`; `lift`, `liftM`; register-file subsets |
| [`Machine/RegisterFragment`](../../../../Silmaril/Machine/RegisterFragment/Defs.lean) | `Frag M`, `OpFrag M`, their categories, `Frag.toOp`, `OpFrag.support`, `OpFrag.supportAdjunction`, `EffectMap` and `Frag.mapEffect` |
| [`Machine/RegisterFragment/Join`](../../../../Silmaril/Machine/RegisterFragment/Join/Defs.lean) | `PMap` under extension, `FlatUB` (flat order, UB on top), embeddings into UB-aware and nondeterministic steps |
| [`Machine/RegisterFragment/Sim`](../../../../Silmaril/Machine/RegisterFragment/Sim/Defs.lean) | `Relator M` and its instances, `Sim` |
| [`Machine/RegisterFragment/Control`](../../../../Silmaril/Machine/RegisterFragment/Control/Defs.lean) | `CFrag M`: steps that return the next address; `forget`, `CFragIso`, `reify` |
| [`Machine/RegisterFragment/Transport`](../../../../Silmaril/Machine/RegisterFragment/Transport/Defs.lean) | `SimHom`, the category `SimCat L` of simulations, `SimCat.transport`, `EffectMap.Preserves`/`Reflects`, `SimCat.mapEffect` |
| [`Machine/RegisterFragment/OpControl`](../../../../Silmaril/Machine/RegisterFragment/OpControl/Defs.lean) | `OpCFrag M`: opcode-partial `CFrag`; `CFrag.toOp`, `OpCFrag.support`, `OpCFrag.forget` |

Each header has a `Thms.lean` beside it. Proofs longer than a few lines are in
`Silmaril/Proofs/Machine/RegisterFrame/` and `Silmaril/Proofs/Machine/RegisterFragment/`.
`Silmaril.Prelude.UB` gains a lawful `Functor UB` instance (`UB.map`), so UB-tagged steps
frame like the others. It has no `Monad` instance.

## Register frames

`RegisterFrame S R` is a very well-behaved lens. `get` reads the registers. `put` replaces
them and keeps the rest of the state. Three laws hold: `get_put`, `put_get` and `put_put`.
Two descriptions are equivalent:

* An explicit split `e : S ≃ R × U` gives `RegisterFrame.ofEquiv e`, and every lift keeps
  the `U` component (`ofEquiv_lift_snd`, `ofEquiv_liftM_snd`).
* Every frame is such a split. `L.Untouched` is the canonical rest, the map `put s` that puts
  registers back into `s`, and `L.equiv : S ≃ R × L.Untouched` (`untouched_lift`,
  `untouched_liftM`).

Frames compose strictly (`comp_assoc`, `id_comp` and `comp_id` all hold by `rfl`). That is why
they, and not explicit products `R × U`, are the arrows: associativity of products holds only
up to isomorphism, so product-based arrows would not form a category on the nose.

`RegisterFrame.subset V P` splits a dependent register file `∀ r, V r`, with per-register
value kinds, into the registers named by a decidable `P` and the rest (Mathlib's
`Equiv.piEquivPiSubtypeProd`). `fileSubset` is the case of a `RegisterFile`, and
`fileSubset_lift_write` shows that writing through the frame is `RegisterFile.write` on the
whole file. A later finite name and kind layout (`RegisterSubset`) for x86 or RISC-V should
instantiate these frames. This change contains no such layout.

A frame assumes **orthogonal storage**: `put` changes nothing outside the fragment's registers,
and `get` reads back exactly what was put. Aliased views are not orthogonal. On x86, `AL`, `AX`,
`EAX` and `RAX` share storage, and a write to `EAX` also clears the top half of `RAX`. Frame the
containing register and express the view inside the step. A hard-wired register (RISC-V `x0`)
likewise belongs in the semantics, not in a frame of a writable file.

## Fragments and their kinds

`Frag M` has `sem : Inst → State → M State` for a lawful functor `M`. The functor fixes the
kind of semantics:

| `M` | Kind | Failure it can express |
| --- | --- | --- |
| `Id` | total deterministic, `Inst → R → R` (`Frag.ofTotal`) | none |
| `Option` | partial deterministic | **no successor** (`none`) |
| `Silmaril.UB` | deterministic with UB | **undefined behaviour** (`.ub`) |
| `Set` | relational | none, or no alternative (`∅`) |
| `Functor.Comp Set UB` | relational with UB alternatives | UB as an alternative |

`OpFrag M` has `sem : Inst → Option (State → M State)`. Its `none` is an **unsupported
opcode**: the instruction has no semantics at all, whatever the state. The three failures
(unsupported opcode, no successor, UB) have different types and are never identified.

### Arrows

`X ⟶ Y` in `Frag M` consists of `reindex : Y.Inst → X.Inst` and
`frame : RegisterFrame Y.State X.State`, with `Y.sem j = frame.liftM (X.sem (reindex j))`.
Each instruction of `Y` runs its `X` counterpart on the framed registers. Every outcome keeps
the untouched part of `Y`'s state (`Frag.Hom.untouched_sem`).

Building arrows:

* `X.reindexAlong ρ`, `X.frameIn L` and `X.pull ρ L` build a target, and `reindexAlongHom`,
  `frameInHom` and `pullHom` build the arrow into it.
* Every arrow out of `X` lands in a pull of `X` (`Frag.Hom.eq_pull`).
* `Frag.Hom.mk'` builds an arrow from the pointwise equation.
* `Frag.ofTotal` builds a total fragment from `Inst → R → R`.

**Reindexing is a total function**, even in `OpFrag`, where an opcode unsupported by the target
is still sent somewhere. Two arrows that differ only there are different arrows. A partial or
many-to-many correspondence (a cospan `Y.Inst → K ← X.Inst`) is not an arrow. Relate such
fragments by a simulation along an instruction relation instead (see below).

In `OpFrag M`, if the target defines an opcode, the source must define the reindexed opcode,
and the two must agree through the frame:
`Y.sem j = some g → (X.sem (reindex j)).map frame.liftM = some g`. The target may leave
opcodes unsupported that the source defines.

### Total inclusion and support restriction

* `Frag.toOp : Frag M ⥤ OpFrag M` supports every opcode. It is fully faithful
  (`Frag.toOpFullyFaithful`, with `Full` and `Faithful` instances).
* `OpFrag.support : OpFrag M ⥤ Frag M` restricts a fragment to its supported opcodes,
  `{i // (X.sem i).isSome}`.
* `OpFrag.supportAdjunction : OpFrag.support ⊣ Frag.toOp`. Through
  `OpFrag.supportHomEquiv X Y`, an arrow from the supported part of `X` to a total `Y`
  corresponds to an opcode-partial arrow `X ⟶ toOp Y`. Because `toOp Y` defines every opcode,
  the source must define each reindexed opcode. The naturality squares hold by `rfl`.

### Changing the kind (edges)

An `EffectMap M N` is a natural transformation `M ⟶ N`, with `EffectMap.id` and
`EffectMap.comp`. It induces the following functors, all of which keep `reindex`, `frame` and
`addr`:

* `Frag.mapEffect η : Frag M ⥤ Frag N`. It is always faithful, and `Frag.mapEffect_full` shows it
  is full when `η` is injective. The identity and composition laws `mapEffect_id` and
  `mapEffect_comp` hold by `rfl`.
* `OpFrag.mapEffect η`, under which an unsupported opcode stays unsupported. Its identity and
  composition laws hold only per object (`OpFrag.mapEffect_id_obj`, `mapEffect_comp_obj`).
* `CFrag.mapEffect η`.

Two commuting results connect these functors:

* `Frag.toOp_comp_mapEffect`: `toOp ⋙ OpFrag.mapEffect η = Frag.mapEffect η ⋙ toOp`, on the nose.
* `OpFrag.supportMapEffectNatIso`: `support ⋙ Frag.mapEffect η ≅ OpFrag.mapEffect η ⋙ support`.
  This is a natural isomorphism, not an equality: it relabels the supported opcodes, because
  being supported is a proposition about `Option.map`.

| Edge | Map | Injective, so `mapEffect` is fully faithful |
| --- | --- | --- |
| `EffectMap.idOption` | `Id → Option`, `some` | yes |
| `EffectMap.idUB` | `Id → UB`, `.ok` | yes |
| `EffectMap.idSet` | `Id → Set`, singleton | yes |
| `EffectMap.optionSet` | `Option → Set`, `none ↦ ∅` | yes |
| `EffectMap.ubSetUB` | `UB → Set ∘ UB`, singleton | yes |
| `EffectMap.setSetUB` | `Set → Set ∘ UB`, image of `.ok` | yes |

These edges are deliberately absent:

* **`UB → Set` (UB as "every state").** This map is not natural:
  `f <$> univ = range f ≠ univ`. So it does not induce a functor on these categories. Relate
  such semantics with `Relator.ub`, where abstract UB allows every concrete outcome.
* **`Option → UB` (no successor as UB).** This map is natural, but it identifies no successor
  with UB. It is therefore not provided.
* **`Set ∘ UB → Set`.** This would need a choice of how to read UB. That choice is left open.

## Order and joins on a fixed carrier

These are **information orders**. The bottom means *unspecified*: nothing is known or promised
yet. Three outcomes are distinct from it, and from each other:

| Outcome | Where it lives |
| --- | --- |
| unsupported opcode | the opcode table: `OpFrag.sem : Inst → Option (…)`, or a `PMap Inst Sem` |
| blocked, no successor | an ordinary result, e.g. `FlatUB.ok none : FlatUB (Option State)` |
| undefined behaviour | `FlatUB.ub`, the top (`FlatUB.ofUB` from `Silmaril.UB`) |

The three orders:

* **`PMap α β := α → Option β`** is ordered by extension: `f ≤ g` when `g` agrees with `f`
  wherever `f` is specified.
  * Its instances are `PartialOrder`, `OrderBot` and, given `DecidableEq β`,
    `SemilatticeInf`. The meet keeps only the inputs where the two maps agree.
  * Two maps are `Compatible` when they agree wherever both are specified.
    `PMap.compatible_iff_bddAbove` shows they have an upper bound exactly in that case, and
    then `PMap.join` is their least upper bound (`PMap.isLUB_join`).
  * On an opcode table `PMap Inst Sem`, a **whole-opcode conflict** is two tables defining the
    same opcode differently. Such tables have no upper bound at all.
* **`FlatUB β`** is its own inductive type, with constructors `undef`, `ok b` and `ub`.
  * `undef` is the bottom, `ub` the top, and `ok b` is comparable only with itself.
  * The order and the bounds need nothing of `β`; the lattice operations need `DecidableEq β`.
  * At each input the join takes the specified side. Two different results join to `ub`: a
    **pointwise conflict** makes only that input UB. The meet is dual.
  * `FlatUB.equivOptionUB : FlatUB β ≃ Option (UB β)` is the explicit shape bridge.
    `ofUB_eq_ub_iff` shows that `ofUB x = ub` exactly when `IsUB x`. No order instance is
    placed on `Option (UB β)`.
* **`α → Set β`** is ordered pointwise by inclusion, and its join is the union of alternatives
  (`rel_sup_apply`). The empty set is the bottom and is absorbed by every union, so to keep
  blocking observable, use `Set (Option State)` with `none` as an explicit alternative.

### Workflow

The end-to-end section of
[`Examples.lean`](../../../../Silmaril/Machine/RegisterFragment/Examples.lean) checks each step:

1. Write each opcode's step on its own registers as `R → FlatUB (Option R)`. For example, `dec`
   decrements and is blocked at zero (`ok none`), while `decPartial` leaves zero unspecified.
2. Collect the opcodes in a table `PMap Inst (R → FlatUB (Option R))`. Two compatible tables
   join (`tableA`, `tableB`). A whole-opcode conflict (`tableA`, `tableC`) has no upper bound.
3. Join two candidate steps for the same opcode pointwise with `⊔`. `dec ⊔ decPartial = dec`,
   while `dec ⊔ keep` is UB at `0` (blocked against a successor) and at every other input.
4. Frame the steps into a larger state with `flatLiftOption L`, which commutes with the join
   (`flatLiftOption_sup`).

The diagrams that commute:

| Statement | Theorem |
| --- | --- |
| `toFlat` and `toRel` are order embeddings | `PMap.toFlat_le_iff`, `PMap.toRel_le_iff` |
| Both preserve meets | `PMap.toFlat_inf`, `PMap.toRel_inf` |
| Both preserve compatible joins | `PMap.toFlat_join`, `PMap.toRel_join` |
| The UB-aware join of two partial maps is UB exactly where both are specified and disagree | `PMap.toFlat_sup_eq_ub_iff` |
| Framing a UB-aware step, possibly blocked, preserves joins, because `put s` is injective | `flatLift_sup`, `flatLiftOption_sup` |
| Framing a relational step preserves unions | `relLift_sup` |
| Mapping results by an injective function preserves UB-aware joins | `FlatUB.map_sup_of_injective` |

For an arbitrary function the result is weaker. `FlatUB.map_sup_le` gives only
`map h x ⊔ map h y ≤ map h (x ⊔ y)`. `FlatUB.map_sup_counterexample` shows that the
inequality can be strict: the constant map `Bool → Unit` sends `ok true ⊔ ok false = ub` to
`ub`, while the join of the images is `ok ()`. Unions do not have this problem.

## Simulations

`Relator M` lifts a relation on states to a relation on outcomes in `M`. A relator is
reflexive on equality, monotone and compositional, and it absorbs `<$>` on either side. The
instances are:

* `Relator.id`;
* `Relator.option`, where no successor must match no successor (`option_none_some`);
* `Relator.ub`, where anything refines abstract UB (`ub_refines`) but concrete UB refines
  only UB (`ub_not_refines_ok`);
* `Relator.set`, the forward simulation;
* `Relator.comp` for composite outcomes.

`Sim L C A P R` states that the concrete fragment `C` is simulated by the abstract fragment
`A`, with instructions related by `P` and states by `R`. Both relations go from concrete to
abstract, and neither has to be a function.

* `Sim.refl` and `Sim.comp` (along `Relation.Comp`) give identities and composition.
  `Sim.mono` weakens the instruction relation.
* `Frag.Hom.sim` and `Frag.Hom.simRev` show that every arrow `f : X ⟶ Y` is a simulation in
  both directions, along the graphs of `f.reindex` and `f.frame.get`, for every relator.

### The category of simulations and transport

`SimHom L C A` bundles a simulation with its instruction and state relations. Two bundled
simulations are equal when their relations are, since the proof is a proposition. `SimCat L`
has fragments as objects and these as arrows, with identities along `Eq` and composition along
`Relation.Comp`. Its laws are those of relational composition, so they need relation
extensionality (`propext`, `funext`).

An arrow `f : X ⟶ Y` of `Frag M` makes `Y` the concrete side and `X` the abstract side. So
transport is contravariant: `SimCat.transport L : (Frag M)ᵒᵖ ⥤ SimCat L` follows the graphs of
`f.reindex` and `f.frame.get`. `SimCat.transportRev L : Frag M ⥤ SimCat L` uses the converse
graphs.

Refinement and framing are separate. A transported arrow keeps exactly `f.reindex` and
`f.frame.get` (`Frag.Hom.toSim_eq_toSim_iff`). It forgets how the frame writes back, so
transport is not faithful (`SimCat.transport_not_faithful`: two frames of `Bool × Bool` around
its first register read the same but write back differently). That the untouched part of the
state is kept is a fact about the structural arrow (`Frag.Hom.untouched_sem`), not about its
transport.

### Changing the kind of a simulation

An effect map `η : EffectMap M N` **preserves** relators `LM` and `LN` when it maps
`LM`-related outcomes to `LN`-related ones (`EffectMap.Preserves`). It **reflects** them when
the converse holds (`EffectMap.Reflects`). Both properties hold for identities and are closed
under composition. A preserving `η` gives `SimCat.mapEffect η : SimCat LM ⥤ SimCat LN`, which
keeps both relations. Its properties:

* It commutes with transport on the nose (`SimCat.transport_comp_mapEffect`,
  `transportRev_comp_mapEffect`).
* It is always faithful, and full when `η` also reflects (`SimCat.mapEffect_full`).
* Its identity and composition laws hold by `rfl`.

| Edge | Relators | Preserves | Reflects |
| --- | --- | --- | --- |
| `idOption` | `id → option` | yes | yes |
| `idUB` | `id → ub` | yes | yes |
| `idSet` | `id → set` | yes | yes |
| `optionSet` | `option → set` | yes | **no** (`EffectMap.optionSet_not_reflects`) |
| `ubSetUB` | `ub → comp set ub` | yes | yes |
| `setSetUB` | `set → comp set ub` | yes | yes |

`Option → Set` does not reflect. Under the forward simulation `Relator.set`, a blocked
concrete step (no alternative) refines any abstract step. Under `Relator.option` it does not.

The embedding diamond commutes. `EffectMap.idUB_comp_ubSetUB` shows that
`Id → UB → Set ∘ UB` and `Id → Set → Set ∘ UB` are the same map, `x ↦ {ok x}`. Hence the
induced functors are equal on fragments (`Frag.mapEffect_diamond`) and on simulations
(`SimCat.mapEffect_diamond`). The triangle `Id → Option → Set = Id → Set` is
`EffectMap.idOption_comp_optionSet`. Blocking and UB stay distinct: `Option → Set → Set ∘ UB`
sends no successor to the empty set, not to `{ub}` (`EffectMap.blocked_ne_ub`). There is
still no `UB → Set` edge.

## Addresses

`CFrag M` has `sem : Inst → State → M (State × Addr)`. The successor registers and the next
address form one outcome, so in `Set` or UB-aware semantics they stay correlated. An arrow
also has an **arbitrary** address map `addr : X.Addr → Y.Addr`, which is covariant:
`Y.sem j s = (fun p => (frame.put s p.1, addr p.2)) <$> X.sem (reindex j) (frame.get s)`.

**The address is output-only.** A step does not read the current address. For a step that
depends on its own address (PC-relative branches and loads, `auipc`, a call that saves a return
address), put the PC in the state, for example `State := Regs × Addr`, and read it there.

* `CFrag.forget : CFrag M ⥤ Frag M` drops the address. `CFrag.mapEffect` changes the outcome
  kind. The two commute: `CFrag.mapEffect_comp_forget` states
  `CFrag.mapEffect η ⋙ CFrag.forget = CFrag.forget ⋙ Frag.mapEffect η`. This is a functor
  equality, but the objects agree only by naturality of `η` (`CFrag.forget_mapEffect_obj`),
  not by `rfl`.
* `CFrag.reifyObj X : Frag M` stores the output address in a register. The state becomes
  `X.State × X.Addr`, and each step overwrites the address register. **No step reads it**:
  `reifyObj` ignores the incoming address. The register records where control went; it is not
  a program counter that drives execution.
* A frame of the reified state must recover the source address from the target one, so `reify`
  is a functor only when the address maps are equivalences. That is the wide subcategory
  `CFragIso M`, with `CFragIso.reify : CFragIso M ⥤ Frag M` and the forgetful
  `CFragIso.toCFrag`.
* For an arbitrary address map there is no such frame. Instead, `CFrag.Hom.reifySim` gives a
  simulation of `reifyObj Y` by `reifyObj X`, relating the address registers by `b = addr a`.
  * The simulation covers only concrete states whose address register lies in the **range** of
    `addr`. `CFrag.Hom.reifyRel_total_iff` shows the relation is total exactly when `addr` is
    surjective.
  * So for a non-surjective map, the square comparing "reify, then relate" with "relate, then
    reify" is lax, holding on the range only. No general commutation is claimed.
  * `CFrag.reify_sim_forget` and `CFrag.forget_sim_reify` relate a reified fragment to its
    forgetful image.

### Opcode-partial control

`OpCFrag M` has `sem : Inst → Option (State → M (State × Addr))`. It relates to `CFrag M` as
`OpFrag M` relates to `Frag M`. In an arrow, a target-defined opcode needs a matching source
definition through the frame and the address map (`OpCFrag.liftStep`).

* `CFrag.toOp : CFrag M ⥤ OpCFrag M` supports every opcode. It is fully faithful.
* `OpCFrag.support : OpCFrag M ⥤ CFrag M` restricts to the supported opcodes, and
  `OpCFrag.supportAdjunction : support ⊣ CFrag.toOp`.
* `OpCFrag.forget : OpCFrag M ⥤ OpFrag M` drops the address. An unsupported opcode stays
  unsupported (`OpCFrag.forget_obj_sem_eq_none_iff`).
* The inclusion square holds on the nose:
  `CFrag.toOp_comp_forget : CFrag.toOp ⋙ OpCFrag.forget = CFrag.forget ⋙ Frag.toOp`.
* The support square is the natural isomorphism
  `OpCFrag.supportForgetNatIso : support ⋙ CFrag.forget ≅ forget ⋙ OpFrag.support`. It
  relabels supported opcodes and uses identity frames.

Transport of control and opcode-partial arrows goes through these functors. For example,
`CFrag.forget.op ⋙ SimCat.transport L` and `OpCFrag.support.op ⋙ CFrag.forget.op ⋙
SimCat.transport L` transport the supported part. No simulation relation is defined directly
on `OpCFrag`.

[`Transport/Examples.lean`](../../../../Silmaril/Machine/RegisterFragment/Transport/Examples.lean)
works through one example of each:

* a framing arrow is transported and composed with a relational refinement;
* `Option → Set` fails to reflect a simulation;
* a three-opcode control table has one unsupported opcode and one opcode that blocks, with
  `#guard` evaluations, its support, the adjunction transpose and the support square.

## Not here yet

* A finite `RegisterSubset` layout of register names and kinds, and x86 or RISC-V instances.
  The generic frames (`RegisterFrame.subset`, `fileSubset`) are ready for them, but no
  architecture is modelled or claimed. The x86 machines in `Machine/X86/RelIsa` are not
  connected.
* Memory. The current address as an input to `CFrag` steps is also absent: put the PC in the
  state instead. Reifying it does not make it an input.
* Change of outcome kind for `OpCFrag`. `CFrag.mapEffect` and `OpFrag.mapEffect` are not
  related to relators; only `Frag.mapEffect` is (`SimCat.mapEffect`).
* Simulations defined directly on opcode-partial fragments, or on `CFrag` with an address
  relation beyond `CFrag.Hom.reifySim`.
* Joins of whole fragments. Joins are stated for steps on a fixed carrier and for opcode
  tables, not as joins of fragments with reindexing and frames, nor as (co)limits in `Frag M`.
* `OpFrag.mapEffect` satisfies its functor laws only objectwise.

## Checking

With dependencies restored (see [development](../../../development.md)):

```sh
lake build --wfail Silmaril.Machine.RegisterFrame.Thms \
  Silmaril.Machine.RegisterFragment.Thms Silmaril.Machine.RegisterFragment.Join.Thms \
  Silmaril.Machine.RegisterFragment.Sim.Thms Silmaril.Machine.RegisterFragment.Control.Thms \
  Silmaril.Machine.RegisterFragment.Transport.Thms \
  Silmaril.Machine.RegisterFragment.OpControl.Thms \
  Silmaril.Machine.RegisterFragment.Examples \
  Silmaril.Machine.RegisterFragment.Transport.Examples Silmaril.Prelude.UB.Examples
scripts/check-layout.sh
```
