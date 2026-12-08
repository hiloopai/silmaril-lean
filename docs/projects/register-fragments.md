# Register fragments

ISA-neutral, register-only instruction semantics. A *fragment* is a set of instruction ids
and a register state, with each instruction's step on that state. Arrows reindex
instructions contravariantly and frame the registers of one fragment inside the state of
another. Nothing here models memory, a particular instruction set or a decoder.

Every module builds with `--wfail`. Nothing uses `sorry` or adds an axiom. The pinned audits
in [`Examples.lean`](../../Silmaril/Machine/RegisterFragment/Examples.lean) list at most
`propext`, `Classical.choice` and `Quot.sound`.

## Modules

| Header | Contents |
| --- | --- |
| [`Machine/RegisterFrame`](../../Silmaril/Machine/RegisterFrame/Defs.lean) | `RegisterFrame S R`: a split of a state into touched registers and an untouched rest; `ofEquiv`, the canonical `Untouched` part and `equiv : S ≃ R × Untouched`; `lift`, `liftM`; register-file subsets |
| [`Machine/RegisterFragment`](../../Silmaril/Machine/RegisterFragment/Defs.lean) | `Frag M`, `OpFrag M`, their categories, `Frag.toOp`, `OpFrag.support`, `OpFrag.supportAdjunction`, `EffectMap` and `Frag.mapEffect` |
| [`Machine/RegisterFragment/Join`](../../Silmaril/Machine/RegisterFragment/Join/Defs.lean) | `PMap` under extension, `FlatUB` (flat order, UB on top), embeddings into UB-aware and nondeterministic steps |
| [`Machine/RegisterFragment/Sim`](../../Silmaril/Machine/RegisterFragment/Sim/Defs.lean) | `Relator M` and its instances, `Sim` |
| [`Machine/RegisterFragment/Control`](../../Silmaril/Machine/RegisterFragment/Control/Defs.lean) | `CFrag M`: steps that return the next address; `forget`, `CFragIso`, `reify` |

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

An `EffectMap M N` is a natural transformation `M ⟶ N`. It induces
`Frag.mapEffect η : Frag M ⥤ Frag N`, which keeps `reindex` and `frame`. The functor is always
faithful. `Frag.mapEffect_full` shows it is full when `η` is injective.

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

* **`PMap α β := α → Option β`** is ordered by extension: `f ≤ g` when `g` agrees with `f`
  wherever `f` is defined. Instances make it a `PartialOrder`, an `OrderBot` and, given
  `DecidableEq β`, a `SemilatticeInf`; the meet keeps only the inputs where the two maps
  agree. Two maps are `Compatible` when they agree wherever both are defined, and
  `PMap.compatible_iff_bddAbove` shows they have an upper bound exactly in that case. Then
  `PMap.join` (prefer `f`, else `g`) is their least upper bound (`PMap.isLUB_join`).
* **`FlatUB β`** is reducibly `Option (UB β)`. It is the flat lattice with undefined at the
  bottom and `.ub` at the top; a result `ok b` sits in between and is comparable only with
  itself. At each input the join takes the defined side, and two different results join to
  UB (UB is the top for disagreement). The meet is dual: UB gives way to the other side, and
  disagreement is undefined. Maps `α → FlatUB β` form the pointwise lattice.
* **`α → Set β`** is ordered pointwise by inclusion, and its join is the union of
  alternatives (`rel_sup_apply`).

The diagrams that commute:

| Statement | Theorem |
| --- | --- |
| `toFlat` and `toRel` are order embeddings | `PMap.toFlat_le_iff`, `PMap.toRel_le_iff` |
| Both preserve meets | `PMap.toFlat_inf`, `PMap.toRel_inf` |
| Both preserve compatible joins | `PMap.toFlat_join`, `PMap.toRel_join` |
| The UB-aware join of two partial maps is UB exactly where both are defined and disagree | `PMap.toFlat_sup_eq_ub_iff` |
| Framing a UB-aware step preserves joins, because `put s` is injective | `flatLift_sup` |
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

## Addresses

`CFrag M` has `sem : Inst → State → M (State × Addr)`. The successor registers and the next
address form one outcome, so in `Set` or UB-aware semantics they stay correlated. An arrow
also has an **arbitrary** address map `addr : X.Addr → Y.Addr`, which is covariant:
`Y.sem j s = (fun p => (frame.put s p.1, addr p.2)) <$> X.sem (reindex j) (frame.get s)`.

* `CFrag.forget : CFrag M ⥤ Frag M` drops the address.
* `CFrag.reifyObj X : Frag M` makes the address a mutable register: the state becomes
  `X.State × X.Addr`, and each step writes the next address. A frame of the reified state
  must recover the source address from the target one, so `reify` is a functor only when the
  address maps are equivalences. That is the wide subcategory `CFragIso M`, with
  `CFragIso.reify : CFragIso M ⥤ Frag M` and the forgetful `CFragIso.toCFrag`.
* For an arbitrary address map there is no such frame. `CFrag.Hom.reifySim` gives instead a
  simulation of `reifyObj Y` by `reifyObj X`, which relates the address registers by `addr`.
  `CFrag.reify_sim_forget` and `CFrag.forget_sim_reify` relate a reified fragment to its
  forgetful image.

## Not here yet

* A finite `RegisterSubset` layout of register names and kinds, and x86 or RISC-V instances.
  The generic frames (`RegisterFrame.subset`, `fileSubset`) are ready for them, but no
  architecture is modelled or claimed. The x86 machines in `Machine/X86/RelIsa` are not
  connected.
* Memory, and the current address as an input to steps. Reify the address as a register to
  get the latter.
* Functorial joins of fragments. Joins are stated for one step on a fixed carrier, not as
  (co)limits in `Frag M`.
* A category of simulations. Simulations compose and have identities, but they are not yet
  packaged as a category, and `mapEffect` is not yet related to the relators.

## Checking

With dependencies restored (see [development](../development.md)):

```sh
lake build --wfail Silmaril.Machine.RegisterFrame.Thms \
  Silmaril.Machine.RegisterFragment.Thms Silmaril.Machine.RegisterFragment.Join.Thms \
  Silmaril.Machine.RegisterFragment.Sim.Thms Silmaril.Machine.RegisterFragment.Control.Thms \
  Silmaril.Machine.RegisterFragment.Examples Silmaril.Prelude.UB.Examples
scripts/check-layout.sh
```
