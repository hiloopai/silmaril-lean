module

public import Silmaril.Machine.RegisterFragment.Control.Defs

/-!
# Opcode-partial address-aware fragments

`OpCFrag M` is to `CFrag M` what `OpFrag M` is to `Frag M`: an opcode's semantics may be absent
(`none`, an **unsupported opcode**), before any state is looked at. A supported opcode's step
returns successor registers and the next address as one outcome, as in `CFrag`.

`X ⟶ Y` (`OpCFrag.Hom`) is a framed reindexing with an output address map, as in `CFrag.Hom`,
required only where the target defines the opcode:
`Y.sem j = some g → (X.sem (reindex j)).map (OpCFrag.liftStep frame addr) = some g`.

The three functors and their squares, as for `OpFrag`:

* `CFrag.toOp : CFrag M ⥤ OpCFrag M`, every opcode supported (total inclusion), fully faithful
  (`CFrag.toOpFullyFaithful`);
* `OpCFrag.support : OpCFrag M ⥤ CFrag M`, restriction to supported opcodes, with
  `support ⊣ toOp` (`OpCFrag.supportAdjunction`);
* `OpCFrag.forget : OpCFrag M ⥤ OpFrag M`, dropping the address; unsupported stays unsupported.

The inclusion square `CFrag.toOp ⋙ OpCFrag.forget = CFrag.forget ⋙ Frag.toOp` holds on the nose
(`OpControl/Thms`). The support square holds up to the natural isomorphism
`OpCFrag.supportForgetNatIso : support ⋙ CFrag.forget ≅ forget ⋙ OpFrag.support`, which
relabels the supported opcodes (being supported is a proposition about `Option.map`).

No memory, no current address as an input, no change of outcome kind for `OpCFrag`.
-/

@[expose] public section

namespace Silmaril.Machine.RegisterFragment

open CategoryTheory

universe u

/-- An opcode-partial address-aware fragment; `none` marks an unsupported opcode. -/
structure OpCFrag (M : Type u → Type u) where
  /-- Instruction ids. -/
  Inst : Type u
  /-- Register states. -/
  State : Type u
  /-- Addresses. -/
  Addr : Type u
  /-- The semantics of the supported opcodes. -/
  sem : Inst → Option (State → M (State × Addr))

variable {M : Type u → Type u} [Functor M] [LawfulFunctor M]

namespace OpCFrag

/-- Frame a control step and map its output address: the `CFrag.Hom` equation as a function. -/
def liftStep {S R A B : Type u} (frame : RegisterFrame S R) (addr : A → B)
    (g : R → M (R × A)) : S → M (S × B) :=
  fun s => CFrag.outMap frame addr s <$> g (frame.get s)

theorem liftStep_id {S A : Type u} (g : S → M (S × A)) :
    liftStep (RegisterFrame.id S) (fun a => a) g = g :=
  funext fun s => id_map (g s)

theorem liftStep_comp {S T R A B C : Type u} (outer : RegisterFrame S T)
    (inner : RegisterFrame T R) (a : A → B) (b : B → C) (g : R → M (R × A)) :
    liftStep (outer.comp inner) (fun x => b (a x)) g = liftStep outer b (liftStep inner a g) :=
  funext fun s => comp_map (CFrag.outMap inner a (outer.get s)) (CFrag.outMap outer b s) _

/-- A framed, address-mapped reindexing of opcode-partial fragments: where `Y` defines an
opcode, `X` defines the reindexed one and agrees through the frame and the address map. -/
@[ext]
structure Hom (X Y : OpCFrag M) where
  /-- Contravariant on instruction ids. -/
  reindex : Y.Inst → X.Inst
  /-- The registers of `X` inside the state of `Y`. -/
  frame : RegisterFrame Y.State X.State
  /-- Covariant on addresses. -/
  addr : X.Addr → Y.Addr
  /-- A target-defined opcode has a matching source definition. -/
  sem_le : ∀ j g, Y.sem j = some g → (X.sem (reindex j)).map (liftStep frame addr) = some g

/-- The identity arrow. -/
def Hom.id (X : OpCFrag M) : Hom X X where
  reindex j := j
  frame := RegisterFrame.id X.State
  addr a := a
  sem_le j g h := by rw [h, Option.map_some, liftStep_id]

/-- Composition. -/
def Hom.comp {X Y Z : OpCFrag M} (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  reindex k := f.reindex (g.reindex k)
  frame := g.frame.comp f.frame
  addr a := g.addr (f.addr a)
  sem_le k h hk := by
    obtain ⟨h', hy, rfl⟩ := Option.map_eq_some_iff.mp (g.sem_le k h hk)
    obtain ⟨h'', hx, rfl⟩ := Option.map_eq_some_iff.mp (f.sem_le _ h' hy)
    rw [hx, Option.map_some, liftStep_comp]

instance : Category (OpCFrag M) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[ext] theorem hom_ext {X Y : OpCFrag M} {f g : X ⟶ Y} (hr : f.reindex = g.reindex)
    (hf : f.frame = g.frame) (ha : f.addr = g.addr) : f = g := Hom.ext hr hf ha

@[simp] theorem id_reindex (X : OpCFrag M) (j : X.Inst) : Hom.reindex (𝟙 X) j = j := rfl
@[simp] theorem id_frame (X : OpCFrag M) : Hom.frame (𝟙 X) = RegisterFrame.id X.State := rfl
@[simp] theorem id_addr (X : OpCFrag M) (a : X.Addr) : Hom.addr (𝟙 X) a = a := rfl
@[simp] theorem comp_reindex {X Y Z : OpCFrag M} (f : X ⟶ Y) (g : Y ⟶ Z) (k : Z.Inst) :
    Hom.reindex (f ≫ g) k = f.reindex (g.reindex k) := rfl
@[simp] theorem comp_frame {X Y Z : OpCFrag M} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.frame (f ≫ g) = g.frame.comp f.frame := rfl
@[simp] theorem comp_addr {X Y Z : OpCFrag M} (f : X ⟶ Y) (g : Y ⟶ Z) (a : X.Addr) :
    Hom.addr (f ≫ g) a = g.addr (f.addr a) := rfl

/-! ## Support restriction -/

/-- The supported opcodes. -/
def Supported (X : OpCFrag M) : Type u := {i : X.Inst // (X.sem i).isSome}

/-- Restrict to the supported opcodes. -/
def supportObj (X : OpCFrag M) : CFrag M where
  Inst := X.Supported
  State := X.State
  Addr := X.Addr
  sem i := (X.sem i.1).get i.2

/-- A target-supported opcode reindexes to a source-supported one. -/
theorem isSome_reindex {X Y : OpCFrag M} (f : X ⟶ Y) (j : Y.Supported) :
    (X.sem (f.reindex j.1)).isSome :=
  option_isSome_of_map_eq_some (f.sem_le j.1 _ (Option.some_get j.2).symm)

/-- The arrow on supported opcodes. -/
def supportMap {X Y : OpCFrag M} (f : X ⟶ Y) : supportObj X ⟶ supportObj Y where
  reindex j := ⟨f.reindex j.1, isSome_reindex f j⟩
  frame := f.frame
  addr := f.addr
  sem_eq j s := congrFun (Option.some.inj ((option_map_some_get _ (isSome_reindex f j) _).symm.trans
    (f.sem_le j.1 _ (Option.some_get j.2).symm))).symm s

/-- **Support restriction.** -/
def support : OpCFrag M ⥤ CFrag M where
  obj := supportObj
  map := supportMap
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ## Forgetting the address -/

/-- Drop the address of each supported opcode. -/
def forgetObj (X : OpCFrag M) : OpFrag M :=
  ⟨X.Inst, X.State, fun i => (X.sem i).map fun g s => Prod.fst <$> g s⟩

/-- Framing commutes with dropping the address. -/
theorem liftM_fst_liftStep {S R A B : Type u} (frame : RegisterFrame S R) (addr : A → B)
    (g : R → M (R × A)) :
    frame.liftM (fun r => (Prod.fst : R × A → R) <$> g r) =
      fun s => (Prod.fst : S × B → S) <$> liftStep frame addr g s :=
  funext fun s => (comp_map Prod.fst (frame.put s) (g (frame.get s))).symm.trans
    (comp_map (CFrag.outMap frame addr s) Prod.fst (g (frame.get s)))

/-- The same reindexing and frame. -/
def forgetMap {X Y : OpCFrag M} (f : X ⟶ Y) : forgetObj X ⟶ forgetObj Y where
  reindex := f.reindex
  frame := f.frame
  sem_le j g h := by
    obtain ⟨g0, hy, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨h0, hx, rfl⟩ := Option.map_eq_some_iff.mp (f.sem_le j g0 hy)
    simp only [forgetObj, hx, Option.map_some]
    exact congrArg some (liftM_fst_liftStep f.frame f.addr h0)

/-- **Forget the address**; an unsupported opcode stays unsupported. -/
def forget : OpCFrag M ⥤ OpFrag M where
  obj := forgetObj
  map := forgetMap
  map_id _ := rfl
  map_comp _ _ := rfl

end OpCFrag

/-! ## Total inclusion and the adjunction -/

namespace CFrag

/-- Every opcode supported. -/
def toOpObj (X : CFrag M) : OpCFrag M := ⟨X.Inst, X.State, X.Addr, fun i => some (X.sem i)⟩

/-- The arrow with every opcode supported. -/
def toOpMap {X Y : CFrag M} (f : X ⟶ Y) : toOpObj X ⟶ toOpObj Y where
  reindex := f.reindex
  frame := f.frame
  addr := f.addr
  sem_le j g h := by
    cases h
    exact congrArg some (funext fun s => (f.sem_eq j s).symm)

/-- **Total inclusion**: an address-aware fragment with every opcode supported. -/
def toOp : CFrag M ⥤ OpCFrag M where
  obj := toOpObj
  map := toOpMap
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The total inclusion is fully faithful. -/
def toOpFullyFaithful : (toOp (M := M)).FullyFaithful where
  preimage g := ⟨g.reindex, g.frame, g.addr, fun j s =>
    (congrFun (Option.some.inj (g.sem_le j _ rfl)) s).symm⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

end CFrag

namespace OpCFrag

/-- Arrows from the supported part of `X` to a total `Y` are opcode-partial arrows
`X ⟶ toOp Y`. -/
def supportHomEquiv (X : OpCFrag M) (Y : CFrag M) :
    (support.obj X ⟶ Y) ≃ (X ⟶ CFrag.toOp.obj Y) where
  toFun g := ⟨fun j => (g.reindex j).1, g.frame, g.addr, fun j h hj => by
    cases hj
    exact (option_map_some_get _ (g.reindex j).2 _).trans
      (congrArg some (funext fun s => (g.sem_eq j s).symm))⟩
  invFun g := ⟨fun j => ⟨g.reindex j, option_isSome_of_map_eq_some (g.sem_le j _ rfl)⟩,
    g.frame, g.addr, fun j s => (congrFun (Option.some.inj
      ((option_map_some_get _ _ _).symm.trans (g.sem_le j _ rfl))) s).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Support restriction is left adjoint to the total inclusion.** -/
def supportAdjunction : (support (M := M)) ⊣ CFrag.toOp :=
  Adjunction.mkOfHomEquiv
    { homEquiv := supportHomEquiv
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

/-! ## The support square -/

/-- Supported opcodes are the same before and after forgetting the address. -/
def supportedForget (X : OpCFrag M) : X.Supported ≃ (forget.obj X).Supported where
  toFun i := ⟨i.1, Option.isSome_map.trans i.2⟩
  invFun i := ⟨i.1, Option.isSome_map.symm.trans i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem sem_supportedForget (X : OpCFrag M) (i : X.Supported) :
    (OpFrag.supportObj (forgetObj X)).sem (supportedForget X i) =
      fun s => Prod.fst <$> (X.sem i.1).get i.2 s :=
  Option.get_map

/-- Restricting to supported opcodes commutes with forgetting the address, up to the
identity-framed relabelling `supportedForget` of supported opcodes. -/
def supportForgetIso (X : OpCFrag M) :
    (support ⋙ CFrag.forget).obj X ≅ (forget ⋙ OpFrag.support).obj X where
  hom := ⟨(supportedForget X).symm, RegisterFrame.id _, fun j =>
    (sem_supportedForget X ((supportedForget X).symm j)).trans
      (RegisterFrame.liftM_id_frame _).symm⟩
  inv := ⟨supportedForget X, RegisterFrame.id _, fun j =>
    ((sem_supportedForget X j).symm.trans (RegisterFrame.liftM_id_frame _).symm)⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- **Support restriction commutes with forgetting the address**, naturally. -/
def supportForgetNatIso : support ⋙ CFrag.forget ≅ forget ⋙ (OpFrag.support (M := M)) :=
  NatIso.ofComponents supportForgetIso fun _ => rfl

end OpCFrag

end Silmaril.Machine.RegisterFragment
