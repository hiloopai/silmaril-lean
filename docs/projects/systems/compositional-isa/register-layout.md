# Register layouts

Finite named, typed register layouts for the ISA-neutral [register fragments](register-fragments.md).
A *layout* says which registers an instruction reads and writes and what kind each one is.
A *renaming* puts a small layout inside a larger one and may add registers. Promoting an
instruction along a renaming runs it on the larger layout and leaves the added registers
untouched. Nothing here models memory, a decoder or a particular instruction set.

Every module builds with `--wfail`. Nothing uses `sorry` or adds an axiom. The pinned audits in
[`Examples.lean`](../../../../Silmaril/Machine/RegisterLayout/Examples.lean) list at most `propext`,
`Classical.choice` and `Quot.sound`.

## Modules

| Header | Contents |
| --- | --- |
| [`Machine/RegisterLayout`](../../../../Silmaril/Machine/RegisterLayout/Defs.lean) | `RegisterSubset V m`, `Reg m`, `kind m r`; `Rename m m'`, `Rename.ofNames`, the category `Layout Name Kind`; `frame V f`, `cell`, `view` |
| [`Machine/RegisterLayout/Fragment`](../../../../Silmaril/Machine/RegisterLayout/Fragment/Defs.lean) | `FrameCat` and `frames : Layout ⥤ FrameCat`; `LayoutFrag`, `toFrag : LayoutFrag ⥤ Frag M`, `promote`; `LayoutCFrag`, `toCFrag : LayoutCFrag ⥤ CFrag M`, `forget` |
| [`Machine/RegisterLayout/Footprint`](../../../../Silmaril/Machine/RegisterLayout/Footprint/Defs.lean) | Footprints of a fixed schema, `Footprint S := Finset (Reg S)`; `Local V F`, `frame V F`, `widen V h`, `widens : Footprint S ⥤ FrameCat`, `ofList` |
| [`Machine/RegisterLayout/Examples`](../../../../Silmaril/Machine/RegisterLayout/Examples.lean) | One instruction on a two-register footprint, promoted into a five-register layout; an alias; axiom pins |

Each header has a `Thms.lean` beside it. Proofs longer than a few lines are in
`Silmaril/Proofs/Machine/RegisterLayout/`.

## Layouts

A layout is `m : Finmap (fun _ : Name => Kind)`: finitely many register names, each with a
kind. `Name` and `Kind` are parameters, and `V : Kind → Type u` gives the values of each kind.

* `Reg m := {n // n ∈ m}` is the set of registers. It is a `Fintype`, built from `m.keys`.
* `kind m r` is the kind the layout gives to `r`.
* `RegisterSubset V m := ∀ r : Reg m, V (kind m r)` holds the register values: one cell per
  name, holding a value of that register's kind.

**Why `Finmap`.** The domain must be finite, membership decidable, and the kinds attached to
the names. `Finmap` gives all three. It is also extensional: two layouts with the same names and
kinds are equal, whatever order they were written in. A plain list would make layouts that
differ only in order unequal. A function `Name → Option Kind` would need separate finiteness
and decidability evidence. The register set is the subtype of the finite domain. It is
`Fintype`, so a name map can be checked by `decide` (see `Rename.ofNames`).

## Renamings: the category of layouts

`Rename m m'` is a name-injective, kind-preserving map `Reg m → Reg m'`:

* `toFun` is the map, and `injective` says it is injective;
* `kind_eq : kind m' (f r) = kind m r` says it keeps kinds.

The registers of `m'` outside the image (`¬ f.InImage r'`) are the **added** registers.
`Rename.id` and `Rename.comp` compose strictly, so `Layout Name Kind`, a layout wrapped as an
object, is a category whose laws hold by `rfl`.

`Rename.ofNames g hkind hinj` builds a renaming from a map of names `g : Name → Name`. It needs
two conditions: `m'.lookup (g r) = m.lookup r` for every register `r` of `m`, and injectivity of
`g` on the registers of `m`. For concrete layouts both are decidable over the finite register
set.

## Frames: the functor to register frames

`frame V f : RegisterFrame (RegisterSubset V m') (RegisterSubset V m)` reuses the core frames.
It is the register-file subset `RegisterFrame.subset` of the image of `f`, followed by the
equivalence of the image with the registers of `m`. That equivalence re-keys the registers
along `f` (Mathlib's computable `Function.Embedding.toEquivRange`) and transports each value
along `kind_eq`. The untouched rest of the frame is exactly the added registers.

| Statement | Theorem |
| --- | --- |
| Selecting through `f` selects the renamed register | `frame_get` |
| A put sets every renamed register and keeps every added one | `frame_put_image`, `frame_put_of_not_image` |
| Functoriality | `frame_id`, `frame_comp` (`frame (f ≫ g) = (frame g).comp (frame f)`) |
| Updating `r` through `f` is updating `f r` | `frame_lift_update` |
| Selecting after an update in the larger layout | `frame_get_update_image`, `frame_get_update_of_not_image` |
| Every outcome of a lifted step keeps every added register, for any lawful outcome functor | `frame_lift_of_not_image`, `frame_liftM_of_not_image` |
| Naturality of selection: cell `r` through `f` is cell `f r`, with its value transported along `kind_eq` | `frame_comp_cell`, `frame_comp_view` |

`FrameCat` is the category whose objects are types. An arrow `A ⟶ B` in it is a frame
`RegisterFrame B A`. `frames V : Layout Name Kind ⥤ FrameCat` is the functor
`m ↦ RegisterSubset V m`, `f ↦ frame V f`.

## Aliases are views, not cells

A layout lists storage cells. An architectural alias is a narrower or overlapping view of a
register, such as the low half of a wide register. It is **not** a second name in the layout. It
is a frame into the one cell it views: `view V m r v := (cell V m r).comp v`. A write through the
alias changes only that cell (`view_put_of_ne`), and two aliases of one cell cannot disagree.
Under a renaming, the alias of `r` becomes the same alias of `f r` (`frame_comp_view`).

A lawful lens is the right shape for a view whose write keeps the rest of the cell. An
architectural write that also changes the rest of the cell is not a lawful lens. One example is
a narrow write that zero-extends. Such a write is an ordinary step on the cell, not a view.

## Layout fragments and promotion

`LayoutFrag Name M V` is a fragment whose state is `RegisterSubset V layout`. It has instruction
ids `Inst` and `sem : Inst → RegisterSubset V layout → M (RegisterSubset V layout)` for a lawful
functor `M`: `Id`, `Option`, `UB`, `Set` and so on, as in `Frag M`. An arrow `X ⟶ Y` consists
of a contravariant `reindex` and a typed renaming `rename : Rename X.layout Y.layout`, with
`Y.sem j = (frame V rename).liftM (X.sem (reindex j))`.

* `LayoutFrag.toFrag : LayoutFrag Name M V ⥤ Frag M` forgets the names. The frame of an arrow
  is `frame V rename`, and its functor laws are `frame_id` and `frame_comp`.
* `X.promote f` runs every instruction of `X` on the larger layout through `f`, and
  `promoteHom X f : X ⟶ X.promote f`. Promotion is functorial (`promote_id`,
  `promote_promote`). Every arrow is a promotion followed by a pure reindexing
  (`Hom.factor`).
* `Hom.sem_of_not_image` and `promote_of_not_image` say that every outcome keeps every added
  register. `promote_get` says the renamed registers evolve as in the source.

`LayoutCFrag Name M V` adds an address type, as `CFrag`. Arrows carry an arbitrary address map,
and `toCFrag : LayoutCFrag ⥤ CFrag M` is a functor. `X.promote f addr` promotes along a
renaming and an address map; use `id` for a fixed address type. `LayoutCFrag.forget` drops the
address. Forgetting the names and then the address gives the same functor as forgetting them in
the other order (`forget_toFrag`, by `rfl`).

## Footprints of a fixed schema

Architecture adapters usually fix one machine layout, the **schema** `S`, and describe each
instruction by the set of schema registers it uses. `Footprint S := Finset (Reg S)` is that
set. Footprints are ordered by `⊆` and joined by `∪`, and membership is decidable, so `≤` and
`Disjoint` on concrete footprints are checked by `decide`. Every footprint reads its kinds from
`S`, so two footprints always agree on a register's type and their join needs no side condition.
Merging two arbitrary `Finmap` layouts needs one: a name might have different kinds in them.

* `Local V F := ∀ r : {r // r ∈ F}, V (kind S r.1)` holds the values of the footprint's
  registers. There is no transport along kinds.
* `frame V F : RegisterFrame (RegisterSubset V S) (Local V F)` is literally
  `RegisterFrame.subset` of `· ∈ F`.
* `widen V (h : F ≤ G) : RegisterFrame (Local V G) (Local V F)` is the frame of `F` inside `G`.
* `Footprint.ofList S names` builds a footprint from register names.

| Statement | Theorem |
| --- | --- |
| Widening agrees with the frames: `(frame V G).comp (widen V h) = frame V F` | `frame_comp_widen`, `frame_lift_widen`; for joins `frame_comp_widen_sup_left/right` |
| Widening is functorial | `widen_refl`, `widen_trans`; the functor `widens V : Footprint S ⥤ FrameCat` |
| A step keeps every register outside its footprint | `frame_put_of_not_mem`, `frame_lift_of_not_mem`, `frame_liftM_of_not_mem` |
| Steps on disjoint footprints do not see each other, and commute | `frame_get_lift_of_disjoint`, `lift_comm_of_disjoint` |

**Banks and single cells.** A kind's values can be one cell (flags, a control register) or a
whole bank (`V k = Fin 32 → BitVec 512`, say). A footprint names schema cells, so a bank is
framed as a whole. Use a view of the bank cell for one element. If instructions must be framed
per element, for example so that writes to different elements commute by
`lift_comm_of_disjoint`, give each element its own name in the schema. Architectural aliases
stay views. They are never extra schema names.

## End-to-end example

[`Examples.lean`](../../../../Silmaril/Machine/RegisterLayout/Examples.lean) uses toy names and
kinds. It models no instruction set.

1. `inc` is `dst := src + 1` on the footprint `{src : word, dst : word}`.
2. `toBig` renames `src ↦ r1` and `dst ↦ r2` into
   `{r0 : word, r1 : word, r2 : word, zf : bit, acc : wide}`. Its conditions are checked by
   `decide`.
3. `incBig := inc.promote toBig`:
   * `incBig_spec` shows it is `Function.update x r2 (x r1 + 1)`;
   * `incBig_r0` shows that the added cell `r0` is untouched, and `incBig_untouched` shows the
     same for every added cell;
   * a concrete state computes by `rfl`.
4. `incArrow` is its arrow in `Frag Id`. `incCBig` repeats the promotion with an address and
   the identity address map.
5. `accLo` is the low half of the `wide` register `acc`, defined as a view. Writing it leaves
   `r1` unchanged.
6. With `big` as a fixed schema, `incFp` is the same instruction on the footprint `{r1, r2}`:
   * it computes by `rfl`;
   * widened to `{r1, r2, zf}`, it is the same step (`frame_lift_widen`);
   * it leaves `r0` untouched;
   * it commutes with a step on the disjoint footprint `{acc}` (`incFp_clearLo_comm`).

## Not here yet

* x86 and RISC-V layouts and instructions. They are meant to stack on this API, for example
  general registers as cells with the narrower names as views, and flags as cells of their own
  kind.
* Memory.
* A bridge between a footprint `F` of `S` and a `Finmap` layout of its own, with a `Rename`
  into `S`. That needs a small adapter, not this API: restrict `S` to `F` and give the
  equivalence of `Local V F` with that layout's `RegisterSubset`.
* Layouts whose kinds change under a renaming, such as widening. A renaming keeps kinds
  exactly.

## Checking

With dependencies restored (see [development](../../../development.md)):

```sh
lake build --wfail Silmaril.Machine.RegisterLayout.Thms \
  Silmaril.Machine.RegisterLayout.Fragment.Thms Silmaril.Machine.RegisterLayout.Footprint.Thms \
  Silmaril.Machine.RegisterLayout.Examples
scripts/check-layout.sh
```
