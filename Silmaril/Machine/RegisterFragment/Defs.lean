module

public import Silmaril.Machine.RegisterFrame.Thms
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.NatIso
public import Mathlib.Control.Functor
public import Mathlib.Data.Set.Functor
public import Silmaril.Prelude.UB.Thms

/-!
# Register-only instruction fragments and framed reindexing

ISA-neutral, register-only instruction semantics: no memory, no addresses (for those see
`RegisterFragment/Control`), no particular instruction set.

## Fragments

`Frag M` is a fragment with step outcomes in a lawful functor `M`: instruction ids `Inst`,
a register state `State`, and `sem : Inst → State → M State`. The outcome functor fixes the
kind of semantics, and the kinds stay apart:

| `M` | kind | `Frag.ofTotal` etc. |
| --- | --- | --- |
| `Id` | total, deterministic: `Inst → R → R` | `Frag.ofTotal` |
| `Option` | deterministic; `none` is **no successor** | |
| `Silmaril.UB` | deterministic; `.ub` is **undefined behaviour** | |
| `Set` | relational (nondeterministic) | |
| `Functor.Comp Set UB` | relational with UB alternatives | |

An **unsupported opcode** is a third thing again, and lives only in `OpFrag`: an opcode whose
semantics is `none` at the level of opcodes, before any state is looked at.

## Arrows: contravariant reindexing with a split frame

`X ⟶ Y` in `Frag M` (`Frag.Hom`) is

* `reindex : Y.Inst → X.Inst` (contravariant on instruction ids), and
* `frame : RegisterFrame Y.State X.State` (a split `Y.State ≃ X.State × Untouched`),

such that every instruction `j` of `Y` is the instruction `reindex j` of `X` run on the framed
registers: `Y.sem j = frame.liftM (X.sem (reindex j))`. Every outcome keeps the untouched part
(`RegisterFrame.untouched_liftM`). Composition composes reindexings and frames; both compose
strictly, so `Frag M` is a category on the nose.

Helpers: `Frag.reindexAlong ρ`, `Frag.frameIn L` and `Frag.pull ρ L` build the target of such an
arrow from `X` (with `reindexAlongHom`, `frameInHom`, `pullHom`), and every arrow out of `X` has a
`pull` as its target (`Frag.Hom.eq_pull`). `Frag.Hom.mk'` builds an arrow from the pointwise
equation. Total fragments are `Frag.ofTotal`.

**Reindexing is a total function.** Every instruction of the target names one source
instruction. A correspondence that is partial (some target instructions have no source
counterpart) or many-to-many (a cospan `Y.Inst → K ← X.Inst`) is not an arrow here: relate the
fragments by a simulation along an instruction relation (`RegisterFragment/Sim`) instead.

## Opcode-partial fragments

`OpFrag M` has `sem : Inst → Option (State → M State)`. In `X ⟶ Y` (`OpFrag.Hom`) wherever the
target `Y` defines `j`, the source must define `reindex j` and match it through the frame:
`Y.sem j = some g → (X.sem (reindex j)).map frame.liftM = some g`. `Y` may leave opcodes
unsupported that `X` defines. `reindex` is still total: an opcode unsupported in `Y` is mapped
somewhere, and two arrows that differ only there are different arrows.

* `Frag.toOp : Frag M ⥤ OpFrag M`, every opcode supported, is fully faithful
  (`Frag.toOpFullyFaithful`).
* `OpFrag.support : OpFrag M ⥤ Frag M` restricts to the supported opcodes, and
  `support ⊣ toOp` (`OpFrag.supportAdjunction`, from `OpFrag.supportHomEquiv`).

## Change of outcome kind

An `EffectMap M N` (a natural transformation of outcome functors, with `EffectMap.id` and
`EffectMap.comp`) induces `Frag.mapEffect η : Frag M ⥤ Frag N`, faithful always and full when
`η` is injective (`RegisterFragment/Thms`), and `OpFrag.mapEffect η : OpFrag M ⥤ OpFrag N`
(unsupported stays unsupported). They commute with the inclusion on the nose
(`Frag.toOp_comp_mapEffect`) and with support restriction up to a natural isomorphism that
relabels supported opcodes (`OpFrag.supportMapEffectNatIso`). Edges here: `Id → Option`,
`Option → Set`, `Id → UB`, `Id → Set`, `UB → Set ∘ UB`, `Set → Set ∘ UB`.
-/

@[expose] public section

namespace Silmaril.Machine.RegisterFragment

open CategoryTheory

universe u

/-- A register-only instruction fragment with step outcomes in `M`. -/
structure Frag (M : Type u → Type u) where
  /-- Instruction ids. -/
  Inst : Type u
  /-- Register states. -/
  State : Type u
  /-- The semantics of each instruction on register states. -/
  sem : Inst → State → M State

/-- An opcode-partial fragment: an opcode is supported when its semantics is `some`. -/
structure OpFrag (M : Type u → Type u) where
  /-- Instruction ids. -/
  Inst : Type u
  /-- Register states. -/
  State : Type u
  /-- The semantics of the supported opcodes; `none` marks an unsupported opcode. -/
  sem : Inst → Option (State → M State)

variable {M : Type u → Type u} [Functor M] [LawfulFunctor M]

namespace Frag

/-- A total fragment, `Inst → R → R`. -/
def ofTotal (Inst State : Type u) (sem : Inst → State → State) : Frag Id :=
  ⟨Inst, State, sem⟩

/-- A framed reindexing: every instruction of `Y` runs the instruction of `X` it is reindexed
to, on the registers of `X` framed in `Y`'s state. -/
@[ext]
structure Hom (X Y : Frag M) where
  /-- Contravariant on instruction ids. -/
  reindex : Y.Inst → X.Inst
  /-- The registers of `X` inside the state of `Y`. -/
  frame : RegisterFrame Y.State X.State
  /-- The semantics of `Y` is the framed semantics of `X`. -/
  sem_eq : ∀ j, Y.sem j = frame.liftM (X.sem (reindex j))

/-- The identity arrow. -/
def Hom.id (X : Frag M) : Hom X X where
  reindex j := j
  frame := RegisterFrame.id X.State
  sem_eq j := (RegisterFrame.liftM_id_frame (X.sem j)).symm

/-- Composition: reindexings and frames compose. -/
def Hom.comp {X Y Z : Frag M} (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  reindex k := f.reindex (g.reindex k)
  frame := g.frame.comp f.frame
  sem_eq k := by rw [g.sem_eq, f.sem_eq, RegisterFrame.comp_liftM]

instance : Category (Frag M) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[ext] theorem hom_ext {X Y : Frag M} {f g : X ⟶ Y} (hr : f.reindex = g.reindex)
    (hf : f.frame = g.frame) : f = g := Hom.ext hr hf

@[simp] theorem id_reindex (X : Frag M) (j : X.Inst) : Hom.reindex (𝟙 X) j = j := rfl
@[simp] theorem id_frame (X : Frag M) : Hom.frame (𝟙 X) = RegisterFrame.id X.State := rfl
@[simp] theorem comp_reindex {X Y Z : Frag M} (f : X ⟶ Y) (g : Y ⟶ Z) (k : Z.Inst) :
    Hom.reindex (f ≫ g) k = f.reindex (g.reindex k) := rfl
@[simp] theorem comp_frame {X Y Z : Frag M} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.frame (f ≫ g) = g.frame.comp f.frame := rfl

/-! ### Building arrows -/

/-- Reindex the instructions of `X` along `ρ : J → X.Inst`, on the same state. -/
def reindexAlong (X : Frag M) {J : Type u} (ρ : J → X.Inst) : Frag M :=
  ⟨J, X.State, fun j => X.sem (ρ j)⟩

/-- The arrow `X ⟶ X.reindexAlong ρ`. -/
def reindexAlongHom (X : Frag M) {J : Type u} (ρ : J → X.Inst) : X ⟶ X.reindexAlong ρ where
  reindex := ρ
  frame := RegisterFrame.id X.State
  sem_eq j := (RegisterFrame.liftM_id_frame (X.sem (ρ j))).symm

/-- Run `X` on the registers framed in a larger state `S`. -/
def frameIn (X : Frag M) {S : Type u} (L : RegisterFrame S X.State) : Frag M :=
  ⟨X.Inst, S, fun i => L.liftM (X.sem i)⟩

/-- The arrow `X ⟶ X.frameIn L`. -/
def frameInHom (X : Frag M) {S : Type u} (L : RegisterFrame S X.State) : X ⟶ X.frameIn L :=
  ⟨fun i => i, L, fun _ => rfl⟩

/-- Reindex and frame at once: instructions `J`, each running `X.sem (ρ j)` on the registers
framed in `S`. Every arrow out of `X` has this target (`Frag.Hom.eq_pull`). -/
def pull (X : Frag M) {J S : Type u} (ρ : J → X.Inst) (L : RegisterFrame S X.State) : Frag M :=
  ⟨J, S, fun j => L.liftM (X.sem (ρ j))⟩

/-- The arrow `X ⟶ X.pull ρ L`. -/
def pullHom (X : Frag M) {J S : Type u} (ρ : J → X.Inst) (L : RegisterFrame S X.State) :
    X ⟶ X.pull ρ L :=
  ⟨ρ, L, fun _ => rfl⟩

/-- An arrow from a proof of the semantic equation, with explicit reindexing and frame. -/
def Hom.mk' {X Y : Frag M} (ρ : Y.Inst → X.Inst) (L : RegisterFrame Y.State X.State)
    (h : ∀ j s, Y.sem j s = L.put s <$> X.sem (ρ j) (L.get s)) : X ⟶ Y :=
  ⟨ρ, L, fun j => funext (h j)⟩

end Frag

namespace OpFrag

/-- A framed reindexing of opcode-partial fragments: where `Y` defines an opcode, `X` defines
the reindexed one and agrees through the frame. -/
@[ext]
structure Hom (X Y : OpFrag M) where
  /-- Contravariant on instruction ids. -/
  reindex : Y.Inst → X.Inst
  /-- The registers of `X` inside the state of `Y`. -/
  frame : RegisterFrame Y.State X.State
  /-- A target-defined opcode has a matching source definition. -/
  sem_le : ∀ j g, Y.sem j = some g → (X.sem (reindex j)).map frame.liftM = some g

/-- The identity arrow. -/
def Hom.id (X : OpFrag M) : Hom X X where
  reindex j := j
  frame := RegisterFrame.id X.State
  sem_le j g h := by rw [h]; simp

/-- Composition: reindexings and frames compose. -/
def Hom.comp {X Y Z : OpFrag M} (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  reindex k := f.reindex (g.reindex k)
  frame := g.frame.comp f.frame
  sem_le k h hk := by
    obtain ⟨h', hy, rfl⟩ := Option.map_eq_some_iff.mp (g.sem_le k h hk)
    obtain ⟨h'', hx, rfl⟩ := Option.map_eq_some_iff.mp (f.sem_le _ h' hy)
    rw [hx, Option.map_some, RegisterFrame.comp_liftM]

instance : Category (OpFrag M) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[ext] theorem hom_ext {X Y : OpFrag M} {f g : X ⟶ Y} (hr : f.reindex = g.reindex)
    (hf : f.frame = g.frame) : f = g := Hom.ext hr hf

@[simp] theorem id_reindex (X : OpFrag M) (j : X.Inst) : Hom.reindex (𝟙 X) j = j := rfl
@[simp] theorem id_frame (X : OpFrag M) : Hom.frame (𝟙 X) = RegisterFrame.id X.State := rfl
@[simp] theorem comp_reindex {X Y Z : OpFrag M} (f : X ⟶ Y) (g : Y ⟶ Z) (k : Z.Inst) :
    Hom.reindex (f ≫ g) k = f.reindex (g.reindex k) := rfl
@[simp] theorem comp_frame {X Y Z : OpFrag M} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.frame (f ≫ g) = g.frame.comp f.frame := rfl

/-- The supported opcodes. -/
def Supported (X : OpFrag M) : Type u := {i : X.Inst // (X.sem i).isSome}

/-- Restrict to the supported opcodes: a fragment with every opcode defined. -/
def supportObj (X : OpFrag M) : Frag M where
  Inst := X.Supported
  State := X.State
  sem i := (X.sem i.1).get i.2

/-- A target-supported opcode reindexes to a source-supported one. -/
theorem isSome_reindex {X Y : OpFrag M} (f : X ⟶ Y) (j : Y.Supported) :
    (X.sem (f.reindex j.1)).isSome := by
  have h := f.sem_le j.1 _ (Option.some_get j.2).symm
  rcases hx : X.sem (f.reindex j.1) with _ | g
  · rw [hx] at h
    cases h
  · rfl

/-- The arrow on supported opcodes. -/
def supportMap {X Y : OpFrag M} (f : X ⟶ Y) : supportObj X ⟶ supportObj Y where
  reindex j := ⟨f.reindex j.1, isSome_reindex f j⟩
  frame := f.frame
  sem_eq j := by
    have h := f.sem_le j.1 _ (Option.some_get j.2).symm
    rw [← Option.some_get (isSome_reindex f j), Option.map_some] at h
    exact (Option.some.inj h).symm

/-- **Support restriction.** -/
def support : OpFrag M ⥤ Frag M where
  obj := supportObj
  map := supportMap
  map_id _ := rfl
  map_comp _ _ := rfl

end OpFrag

namespace Frag

/-- Every opcode supported. -/
def toOpObj (X : Frag M) : OpFrag M := ⟨X.Inst, X.State, fun i => some (X.sem i)⟩

/-- The arrow with every opcode supported. -/
def toOpMap {X Y : Frag M} (f : X ⟶ Y) : toOpObj X ⟶ toOpObj Y where
  reindex := f.reindex
  frame := f.frame
  sem_le j g h := by
    cases h
    simp [toOpObj, f.sem_eq j]

/-- **Total inclusion**: a fragment with every opcode supported. -/
def toOp : Frag M ⥤ OpFrag M where
  obj := toOpObj
  map := toOpMap
  map_id _ := rfl
  map_comp _ _ := rfl

end Frag

/-! ## Total inclusion and support restriction -/

theorem Frag.toOp_preimage_sem_eq {X Y : Frag M} (g : Frag.toOp.obj X ⟶ Frag.toOp.obj Y)
    (j : Y.Inst) : Y.sem j = g.frame.liftM (X.sem (g.reindex j)) :=
  (Option.some.inj (g.sem_le j (Y.sem j) rfl)).symm

theorem option_map_some_get {α β : Type u} (o : Option α) (h : o.isSome) (f : α → β) :
    o.map f = some (f (o.get h)) := by
  cases o with
  | none => simp at h
  | some a => rfl

theorem option_isSome_of_map_eq_some {α β : Type u} {o : Option α} {f : α → β} {b : β}
    (h : o.map f = some b) : o.isSome := by
  cases o with
  | none => simp at h
  | some a => rfl

/-- An arrow out of the supported part, read as an opcode-partial arrow. -/
def OpFrag.supportToOp {X : OpFrag M} {Y : Frag M} (g : OpFrag.support.obj X ⟶ Y) :
    X ⟶ Frag.toOp.obj Y where
  reindex j := (g.reindex j).1
  frame := g.frame
  sem_le j h hj := by
    cases hj
    exact (option_map_some_get _ (g.reindex j).2 _).trans (congrArg some (g.sem_eq j).symm)

/-- An opcode-partial arrow into a total fragment, restricted to supported opcodes. -/
def OpFrag.toOpToSupport {X : OpFrag M} {Y : Frag M} (g : X ⟶ Frag.toOp.obj Y) :
    OpFrag.support.obj X ⟶ Y where
  reindex j := ⟨g.reindex j, option_isSome_of_map_eq_some (g.sem_le j (Y.sem j) rfl)⟩
  frame := g.frame
  sem_eq j :=
    (Option.some.inj ((option_map_some_get _ _ _).symm.trans (g.sem_le j (Y.sem j) rfl))).symm

/-- The total inclusion is fully faithful. -/
def Frag.toOpFullyFaithful : (Frag.toOp (M := M)).FullyFaithful where
  preimage g := ⟨g.reindex, g.frame, Frag.toOp_preimage_sem_eq g⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- Arrows from the supported part of `X` to a total `Y` are opcode-partial arrows
`X ⟶ toOp Y`. -/
def OpFrag.supportHomEquiv (X : OpFrag M) (Y : Frag M) :
    (OpFrag.support.obj X ⟶ Y) ≃ (X ⟶ Frag.toOp.obj Y) where
  toFun := OpFrag.supportToOp
  invFun := OpFrag.toOpToSupport
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Support restriction is left adjoint to the total inclusion.** -/
def OpFrag.supportAdjunction : (OpFrag.support (M := M)) ⊣ Frag.toOp :=
  Adjunction.mkOfHomEquiv
    { homEquiv := OpFrag.supportHomEquiv
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

/-! ## Change of outcome kind -/

/-- A natural transformation of outcome functors. -/
structure EffectMap (M N : Type u → Type u) [Functor M] [Functor N] where
  /-- The component at `α`. -/
  app : ∀ {α : Type u}, M α → N α
  /-- Naturality. -/
  naturality : ∀ {α β : Type u} (f : α → β) (x : M α), app (f <$> x) = f <$> app x

variable {N : Type u → Type u} [Functor N] [LawfulFunctor N]

namespace Frag

/-- Read the outcomes of a fragment in another functor. -/
def mapEffectObj (η : EffectMap M N) (X : Frag M) : Frag N :=
  ⟨X.Inst, X.State, fun i s => η.app (X.sem i s)⟩

/-- The same reindexing and frame. -/
def mapEffectMap (η : EffectMap M N) {X Y : Frag M} (f : X ⟶ Y) :
    mapEffectObj η X ⟶ mapEffectObj η Y where
  reindex := f.reindex
  frame := f.frame
  sem_eq j := funext fun s =>
    (congrArg η.app (congrFun (f.sem_eq j) s)).trans (η.naturality _ _)

/-- **Change of outcome kind** along a natural transformation. -/
def mapEffect (η : EffectMap M N) : Frag M ⥤ Frag N where
  obj := mapEffectObj η
  map := mapEffectMap η
  map_id _ := rfl
  map_comp _ _ := rfl

end Frag

namespace EffectMap

/-- A total step has exactly one successor. -/
def idOption : EffectMap Id Option := ⟨fun x => some x, fun _ _ => rfl⟩

/-- A total step has no UB. -/
def idUB : EffectMap Id UB := ⟨fun x => .ok x, fun _ _ => rfl⟩

/-- A total step has one alternative. -/
def idSet : EffectMap Id Set := ⟨fun x => {x}, fun _ _ => Set.image_singleton.symm⟩

/-- No successor is no alternative; one successor is one alternative. -/
def optionSet : EffectMap Option Set where
  app o := {a | o = some a}
  naturality f o := by
    cases o <;> ext b <;> simp [eq_comm]

/-- A deterministic UB-tagged step has one alternative, itself possibly UB. -/
def ubSetUB : EffectMap UB (Functor.Comp Set UB) where
  app x := Functor.Comp.mk {x}
  naturality f x := by
    show Functor.Comp.mk {f <$> x} = Functor.Comp.mk ((f <$> ·) <$> ({x} : Set (UB _)))
    rw [Set.fmap_eq_image, Set.image_singleton]

/-- A relational step without UB has only ordinary alternatives. -/
def setSetUB : EffectMap Set (Functor.Comp Set UB) where
  app X := Functor.Comp.mk (UB.ok '' X)
  naturality f X := by
    show Functor.Comp.mk (UB.ok '' (f '' X)) = Functor.Comp.mk ((f <$> ·) <$> (UB.ok '' X))
    rw [Set.fmap_eq_image, Set.image_image, Set.image_image]
    rfl

/-- The identity. -/
protected def id (M : Type u → Type u) [Functor M] : EffectMap M M :=
  ⟨fun x => x, fun _ _ => rfl⟩

/-- Composition. -/
protected def comp {P : Type u → Type u} [Functor P] (η : EffectMap M N) (θ : EffectMap N P) :
    EffectMap M P where
  app x := θ.app (η.app x)
  naturality f x := by rw [η.naturality, θ.naturality]

end EffectMap

namespace OpFrag

/-- Read the outcomes of the supported opcodes in another functor. -/
def mapEffectObj (η : EffectMap M N) (X : OpFrag M) : OpFrag N :=
  ⟨X.Inst, X.State, fun i => (X.sem i).map fun g s => η.app (g s)⟩

/-- The same reindexing and frame. -/
def mapEffectMap (η : EffectMap M N) {X Y : OpFrag M} (f : X ⟶ Y) :
    mapEffectObj η X ⟶ mapEffectObj η Y where
  reindex := f.reindex
  frame := f.frame
  sem_le j g h := by
    obtain ⟨g0, hy, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨f0, hx, rfl⟩ := Option.map_eq_some_iff.mp (f.sem_le j g0 hy)
    change ((X.sem (f.reindex j)).map _).map _ = _
    rw [hx]
    exact congrArg some (funext fun s => (η.naturality _ _).symm)

/-- **Change of outcome kind** for opcode-partial fragments; unsupported stays unsupported. -/
def mapEffect (η : EffectMap M N) : OpFrag M ⥤ OpFrag N where
  obj := mapEffectObj η
  map := mapEffectMap η
  map_id _ := rfl
  map_comp _ _ := rfl

omit [LawfulFunctor M] [LawfulFunctor N] in
theorem isSome_mapEffect (η : EffectMap M N) (X : OpFrag M) (i : X.Inst) :
    ((mapEffectObj η X).sem i).isSome = (X.sem i).isSome :=
  Option.isSome_map

/-- Supported opcodes are the same before and after a change of outcome kind. -/
def supportedMapEffect (η : EffectMap M N) (X : OpFrag M) :
    X.Supported ≃ (mapEffectObj η X).Supported where
  toFun i := ⟨i.1, (isSome_mapEffect η X i.1).trans i.2⟩
  invFun i := ⟨i.1, (isSome_mapEffect η X i.1).symm.trans i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [LawfulFunctor M] [LawfulFunctor N] in
theorem sem_supportedMapEffect (η : EffectMap M N) (X : OpFrag M) (i : X.Supported) :
    (supportObj (mapEffectObj η X)).sem (supportedMapEffect η X i) =
      fun s => η.app ((X.sem i.1).get i.2 s) :=
  Option.get_map

/-- Restricting to supported opcodes commutes with a change of outcome kind, up to the
identity-framed relabelling `supportedMapEffect` of supported opcodes. -/
def supportMapEffectIso (η : EffectMap M N) (X : OpFrag M) :
    (support ⋙ Frag.mapEffect η).obj X ≅ (mapEffect η ⋙ support).obj X where
  hom := ⟨(supportedMapEffect η X).symm, RegisterFrame.id _, fun j =>
    (sem_supportedMapEffect η X ((supportedMapEffect η X).symm j)).trans
      (RegisterFrame.liftM_id_frame _).symm⟩
  inv := ⟨supportedMapEffect η X, RegisterFrame.id _, fun j =>
    ((sem_supportedMapEffect η X j).symm.trans (RegisterFrame.liftM_id_frame _).symm)⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- **Support restriction commutes with change of outcome kind**, naturally. -/
def supportMapEffectNatIso (η : EffectMap M N) :
    support ⋙ Frag.mapEffect η ≅ mapEffect η ⋙ support :=
  NatIso.ofComponents (supportMapEffectIso η) fun _ => rfl

end OpFrag

end Silmaril.Machine.RegisterFragment
