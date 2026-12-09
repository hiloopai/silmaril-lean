module

public import Silmaril.Machine.RegisterLayout.Thms
public import Silmaril.Machine.RegisterFragment.Control.Thms

/-!
# Fragments over finite named register layouts

ISA-neutral and register-only. This module connects the layouts of
`Silmaril/Machine/RegisterLayout/Defs.lean` to the generic frames and fragments of
`Machine/RegisterFrame` and `Machine/RegisterFragment`.

## Frames as a category

`FrameCat` has types as objects and, from `A` to `B`, the frames `RegisterFrame B A` of `A`
inside `B`. Composition is `RegisterFrame.comp`; the laws hold by definition.
`RegisterLayout.frames V : Layout Name Kind ⥤ FrameCat` sends a layout to its register values
`RegisterSubset V m` and a renaming to its frame (`frame_id`, `frame_comp`).

## Layout fragments

`LayoutFrag Name M V` is a fragment whose state is `RegisterSubset V layout` for a finite named
layout: instruction ids `Inst` and `sem : Inst → RegisterSubset V layout → M (…)`. An arrow
`X ⟶ Y` is a contravariant `reindex : Y.Inst → X.Inst` and a **typed renaming**
`rename : Rename X.layout Y.layout` (which may add registers), with
`Y.sem j = (frame V rename).liftM (X.sem (reindex j))`.

* `LayoutFrag.toFrag : LayoutFrag Name M V ⥤ Frag M` forgets the names: the state becomes
  `RegisterSubset V layout` and the frame of an arrow is `frame V rename`.
* `LayoutFrag.promote X f` runs every instruction of `X` on the registers of a larger layout
  through the renaming `f`; `promoteHom X f : X ⟶ X.promote f`. Every arrow is a promotion
  followed by a pure reindexing (`LayoutFrag.Hom.factor`).

## With addresses

`LayoutCFrag Name M V` adds an address type and next addresses, as `CFrag`: arrows carry an
arbitrary address map `addr : X.Addr → Y.Addr`, and `LayoutCFrag.toCFrag` is a functor to
`CFrag M`. `LayoutCFrag.promote X f addr` promotes along a renaming and an address map (`id`
for a fixed address type). `LayoutCFrag.forget` drops the address; it commutes with `toFrag`
and `CFrag.forget` (`LayoutCFrag.forget_toFrag`).
-/

@[expose] public section

namespace Silmaril.Machine.RegisterLayout

open CategoryTheory RegisterFragment

universe u w

/-! ## The category of frames -/

/-- Types, with frames as arrows: an arrow `A ⟶ B` is a frame of `A` inside `B`. -/
def FrameCat : Type (u + 1) := Type u

instance : Category.{u} FrameCat.{u} where
  Hom A B := RegisterFrame B A
  id A := RegisterFrame.id A
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable {Name : Type u} {Kind : Type w} [DecidableEq Name]

/-- **Layouts to frames**: register values of a layout, and the frame of a renaming. -/
def frames (V : Kind → Type u) : Layout Name Kind ⥤ FrameCat.{u} where
  obj X := RegisterSubset V X.regs
  map f := frame V f
  map_id _ := frame_id
  map_comp f g := frame_comp f g

/-! ## Layout fragments -/

/-- A fragment whose register state is the register values of a finite named layout. -/
structure LayoutFrag (Name : Type u) {Kind : Type w} [DecidableEq Name] (M : Type u → Type u)
    (V : Kind → Type u) where
  /-- The registers the fragment reads and writes. -/
  layout : Finmap (fun _ : Name => Kind)
  /-- Instruction ids. -/
  Inst : Type u
  /-- The semantics of each instruction. -/
  sem : Inst → RegisterSubset V layout → M (RegisterSubset V layout)

variable {M : Type u → Type u} [Functor M] [LawfulFunctor M] {V : Kind → Type u}

namespace LayoutFrag

/-- A reindexing with a typed renaming of registers. -/
@[ext]
structure Hom (X Y : LayoutFrag Name M V) where
  /-- Contravariant on instruction ids. -/
  reindex : Y.Inst → X.Inst
  /-- The registers of `X`, renamed into `Y`'s layout; the others are added. -/
  rename : Rename X.layout Y.layout
  /-- The semantics of `Y` is the framed semantics of `X`. -/
  sem_eq : ∀ j, Y.sem j = (frame V rename).liftM (X.sem (reindex j))

/-- The identity arrow. -/
def Hom.id (X : LayoutFrag Name M V) : Hom X X where
  reindex j := j
  rename := Rename.id X.layout
  sem_eq j := by rw [frame_id, RegisterFrame.liftM_id_frame]

/-- Composition: reindexings and renamings compose. -/
def Hom.comp {X Y Z : LayoutFrag Name M V} (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  reindex k := f.reindex (g.reindex k)
  rename := f.rename.comp g.rename
  sem_eq k := by rw [g.sem_eq, f.sem_eq, frame_comp, RegisterFrame.comp_liftM]

instance : Category (LayoutFrag Name M V) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[ext] theorem hom_ext {X Y : LayoutFrag Name M V} {f g : X ⟶ Y} (hr : f.reindex = g.reindex)
    (hn : f.rename = g.rename) : f = g := Hom.ext hr hn

/-- The generic fragment: names forgotten, state `RegisterSubset V layout`. -/
def toFragObj (X : LayoutFrag Name M V) : Frag M :=
  ⟨X.Inst, RegisterSubset V X.layout, X.sem⟩

/-- **Layout fragments to generic fragments**: an arrow's frame is the frame of its renaming. -/
def toFrag : LayoutFrag Name M V ⥤ Frag M where
  obj := toFragObj
  map f := ⟨f.reindex, frame V f.rename, f.sem_eq⟩
  map_id _ := Frag.hom_ext rfl frame_id
  map_comp f g := Frag.hom_ext rfl (frame_comp f.rename g.rename)

/-- **Promotion**: run every instruction of `X` on a larger layout through the renaming `f`. -/
def promote (X : LayoutFrag Name M V) {m' : Finmap (fun _ : Name => Kind)}
    (f : Rename X.layout m') : LayoutFrag Name M V :=
  ⟨m', X.Inst, fun j => (frame V f).liftM (X.sem j)⟩

/-- The promotion arrow: same instructions, renamed registers. -/
def promoteHom (X : LayoutFrag Name M V) {m' : Finmap (fun _ : Name => Kind)}
    (f : Rename X.layout m') : X ⟶ X.promote f :=
  ⟨fun j => j, f, fun _ => rfl⟩

/-- The rest of an arrow after promotion: a pure reindexing, with the identity renaming. -/
def Hom.fromPromote {X Y : LayoutFrag Name M V} (f : X ⟶ Y) : X.promote f.rename ⟶ Y where
  reindex := f.reindex
  rename := Rename.id Y.layout
  sem_eq j := by
    show _ = (frame V (Rename.id Y.layout)).liftM ((frame V f.rename).liftM _)
    rw [frame_id, RegisterFrame.liftM_id_frame]
    exact f.sem_eq j

end LayoutFrag

/-! ## Layout fragments with addresses -/

/-- A layout fragment whose steps also produce the next address, as `CFrag`. -/
structure LayoutCFrag (Name : Type u) {Kind : Type w} [DecidableEq Name] (M : Type u → Type u)
    (V : Kind → Type u) where
  /-- The registers the fragment reads and writes. -/
  layout : Finmap (fun _ : Name => Kind)
  /-- Instruction ids. -/
  Inst : Type u
  /-- Addresses. -/
  Addr : Type u
  /-- Successor registers and next address, as one outcome. -/
  sem : Inst → RegisterSubset V layout → M (RegisterSubset V layout × Addr)

namespace LayoutCFrag

/-- A reindexing with a typed renaming and an arbitrary address map. -/
@[ext]
structure Hom (X Y : LayoutCFrag Name M V) where
  /-- Contravariant on instruction ids. -/
  reindex : Y.Inst → X.Inst
  /-- The registers of `X`, renamed into `Y`'s layout; the others are added. -/
  rename : Rename X.layout Y.layout
  /-- Covariant on addresses. -/
  addr : X.Addr → Y.Addr
  /-- The semantics of `Y` is the framed, address-mapped semantics of `X`. -/
  sem_eq : ∀ j s, Y.sem j s =
    CFrag.outMap (frame V rename) addr s <$> X.sem (reindex j) ((frame V rename).get s)

/-- The identity arrow. -/
def Hom.id (X : LayoutCFrag Name M V) : Hom X X where
  reindex j := j
  rename := Rename.id X.layout
  addr a := a
  sem_eq j s := by rw [frame_id]; exact (id_map (X.sem j s)).symm

/-- Composition. -/
def Hom.comp {X Y Z : LayoutCFrag Name M V} (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  reindex k := f.reindex (g.reindex k)
  rename := f.rename.comp g.rename
  addr a := g.addr (f.addr a)
  sem_eq k s := by
    rw [frame_comp, g.sem_eq, f.sem_eq, ← comp_map]
    rfl

instance : Category (LayoutCFrag Name M V) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[ext] theorem hom_ext {X Y : LayoutCFrag Name M V} {f g : X ⟶ Y} (hr : f.reindex = g.reindex)
    (hn : f.rename = g.rename) (ha : f.addr = g.addr) : f = g := Hom.ext hr hn ha

/-- The generic address-aware fragment. -/
def toCFragObj (X : LayoutCFrag Name M V) : CFrag M :=
  ⟨X.Inst, RegisterSubset V X.layout, X.Addr, X.sem⟩

/-- **To generic address-aware fragments.** -/
def toCFrag : LayoutCFrag Name M V ⥤ CFrag M where
  obj := toCFragObj
  map f := ⟨f.reindex, frame V f.rename, f.addr, f.sem_eq⟩
  map_id _ := CFrag.hom_ext rfl frame_id rfl
  map_comp f g := CFrag.hom_ext rfl (frame_comp f.rename g.rename) rfl

/-- **Promotion** along a renaming and an address map (`id` for a fixed address type). -/
def promote (X : LayoutCFrag Name M V) {m' : Finmap (fun _ : Name => Kind)}
    (f : Rename X.layout m') {B : Type u} (addr : X.Addr → B) : LayoutCFrag Name M V :=
  ⟨m', X.Inst, B, fun j s => CFrag.outMap (frame V f) addr s <$> X.sem j ((frame V f).get s)⟩

/-- The promotion arrow. -/
def promoteHom (X : LayoutCFrag Name M V) {m' : Finmap (fun _ : Name => Kind)}
    (f : Rename X.layout m') {B : Type u} (addr : X.Addr → B) : X ⟶ X.promote f addr :=
  ⟨fun j => j, f, addr, fun _ _ => rfl⟩

/-- Drop the address. -/
def forgetObj (X : LayoutCFrag Name M V) : LayoutFrag Name M V :=
  ⟨X.layout, X.Inst, fun i s => Prod.fst <$> X.sem i s⟩

/-- **Forget the address.** -/
def forget : LayoutCFrag Name M V ⥤ LayoutFrag Name M V where
  obj := forgetObj
  map f := ⟨f.reindex, f.rename, fun j => funext fun s =>
    (congrArg (Prod.fst <$> ·) (f.sem_eq j s)).trans
      ((comp_map _ _ _).symm.trans (comp_map Prod.fst ((frame V f.rename).put s) _))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end LayoutCFrag

end Silmaril.Machine.RegisterLayout
