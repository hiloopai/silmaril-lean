module

public import Silmaril.Machine.RegisterFragment.Sim.Defs

/-!
# Address-aware register fragments: correlated successor and output address

`CFrag M` is a register-only fragment whose instructions also choose where control goes next:
`sem : Inst → State → M (State × Addr)`. The successor registers and the next address are one
outcome, so in a nondeterministic (`Set`) or UB-aware semantics they stay correlated: an
alternative is a pair, not a register alternative and an independent address alternative.

**The address is output-only.** A step does not read the current address: `sem` sees only
`State`. An instruction whose result depends on its own address (PC-relative branches and
loads, `auipc`, `call` pushing a return address) must have that address *in its state*: put the
PC in `State` (for instance `State := Regs × Addr`) and read it there. There is no memory here.

## Arrows

`X ⟶ Y` in `CFrag M` (`CFrag.Hom`) is a framed reindexing (`reindex : Y.Inst → X.Inst`,
`frame : RegisterFrame Y.State X.State`) with an **arbitrary output address map**
`addr : X.Addr → Y.Addr`:
`Y.sem j s = (fun p => (frame.put s p.1, addr p.2)) <$> X.sem (reindex j) (frame.get s)`.
Address maps compose covariantly; `CFrag M` is a category on the nose. `CFrag.mapEffect`
changes the outcome kind.

## Forgetting and reifying the address

* `CFrag.forget : CFrag M ⥤ Frag M` drops the address (`Prod.fst <$> ·`).
* `CFrag.reifyObj X : Frag M` stores the output address in a register: its state is
  `X.State × X.Addr`, each step overwrites the address register, and **no step reads it**
  (`reifyObj` ignores the incoming address). It is a record of where control went, not a
  program counter that drives execution.
* To frame `Y.State × Y.Addr` around `X.State × X.Addr`, the frame must recover an `X`-address
  from a `Y`-address, so `reify` is a functor only on the wide subcategory `CFragIso M` whose
  address maps are equivalences: `CFragIso.reify : CFragIso M ⥤ Frag M` (with
  `CFragIso.toCFrag : CFragIso M ⥤ CFrag M`).
* For an arbitrary address map there is no frame. `CFrag.Hom.reifySim` (`Control/Thms`) is a
  simulation of `reifyObj Y` by `reifyObj X` relating address registers by `b = addr a`. It
  covers only concrete states whose address register lies in the **range** of `addr`; the
  relation is total exactly when `addr` is surjective (`CFrag.Hom.reifyRel_total_iff`). So the
  square "reify, then relate" against "relate, then reify" is lax for a non-surjective address
  map, and no general commutation is claimed. `CFrag.reify_sim_forget` and
  `CFrag.forget_sim_reify` relate a reified fragment and its forgetful image.
-/

@[expose] public section

namespace Silmaril.Machine.RegisterFragment

open CategoryTheory

universe u

/-- A register-only fragment whose steps also produce the next address. -/
structure CFrag (M : Type u → Type u) where
  /-- Instruction ids. -/
  Inst : Type u
  /-- Register states. -/
  State : Type u
  /-- Addresses. -/
  Addr : Type u
  /-- The semantics: successor registers and next address, as one outcome. -/
  sem : Inst → State → M (State × Addr)

variable {M : Type u → Type u} [Functor M] [LawfulFunctor M]

namespace CFrag

/-- The outcome map of an arrow: put the registers back, map the address. -/
def outMap {S R A B : Type u} (frame : RegisterFrame S R) (addr : A → B) (s : S) :
    R × A → S × B :=
  fun p => (frame.put s p.1, addr p.2)

/-- A framed reindexing with an arbitrary map of output addresses. -/
@[ext]
structure Hom (X Y : CFrag M) where
  /-- Contravariant on instruction ids. -/
  reindex : Y.Inst → X.Inst
  /-- The registers of `X` inside the state of `Y`. -/
  frame : RegisterFrame Y.State X.State
  /-- Covariant on addresses: where `X` jumps, `Y` jumps to `addr` of it. -/
  addr : X.Addr → Y.Addr
  /-- The semantics of `Y` is the framed, address-mapped semantics of `X`. -/
  sem_eq : ∀ j s, Y.sem j s = outMap frame addr s <$> X.sem (reindex j) (frame.get s)

/-- The identity arrow. -/
def Hom.id (X : CFrag M) : Hom X X where
  reindex j := j
  frame := RegisterFrame.id X.State
  addr a := a
  sem_eq j s := (id_map (X.sem j s)).symm

/-- Composition. -/
def Hom.comp {X Y Z : CFrag M} (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  reindex k := f.reindex (g.reindex k)
  frame := g.frame.comp f.frame
  addr a := g.addr (f.addr a)
  sem_eq k s := by
    rw [g.sem_eq, f.sem_eq, ← comp_map]
    rfl

instance : Category (CFrag M) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[ext] theorem hom_ext {X Y : CFrag M} {f g : X ⟶ Y} (hr : f.reindex = g.reindex)
    (hf : f.frame = g.frame) (ha : f.addr = g.addr) : f = g := Hom.ext hr hf ha

/-- Drop the address. -/
def forgetObj (X : CFrag M) : Frag M := ⟨X.Inst, X.State, fun i s => Prod.fst <$> X.sem i s⟩

/-- The same reindexing and frame. -/
def forgetMap {X Y : CFrag M} (f : X ⟶ Y) : forgetObj X ⟶ forgetObj Y where
  reindex := f.reindex
  frame := f.frame
  sem_eq j := funext fun s =>
    (congrArg (Prod.fst <$> ·) (f.sem_eq j s)).trans
      ((comp_map _ _ _).symm.trans (comp_map Prod.fst (f.frame.put s) _))

/-- **Forget the address.** -/
def forget : CFrag M ⥤ Frag M where
  obj := forgetObj
  map := forgetMap
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **Reify the output address** as a register: the state is registers and address, each step
overwrites the address register, and no step reads it. -/
def reifyObj (X : CFrag M) : Frag M := ⟨X.Inst, X.State × X.Addr, fun i p => X.sem i p.1⟩

/-- Read the outcomes in another functor. -/
def mapEffectObj {N : Type u → Type u} [Functor N] (η : EffectMap M N) (X : CFrag M) : CFrag N :=
  ⟨X.Inst, X.State, X.Addr, fun i s => η.app (X.sem i s)⟩

/-- The same reindexing, frame and address map. -/
def mapEffectMap {N : Type u → Type u} [Functor N] [LawfulFunctor N] (η : EffectMap M N)
    {X Y : CFrag M} (f : X ⟶ Y) : mapEffectObj η X ⟶ mapEffectObj η Y where
  reindex := f.reindex
  frame := f.frame
  addr := f.addr
  sem_eq j s := (congrArg η.app (f.sem_eq j s)).trans (η.naturality _ _)

/-- **Change of outcome kind** for address-aware fragments. -/
def mapEffect {N : Type u → Type u} [Functor N] [LawfulFunctor N] (η : EffectMap M N) :
    CFrag M ⥤ CFrag N where
  obj := mapEffectObj η
  map := mapEffectMap η
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem id_reindex (X : CFrag M) (j : X.Inst) : Hom.reindex (𝟙 X) j = j := rfl
@[simp] theorem id_frame (X : CFrag M) : Hom.frame (𝟙 X) = RegisterFrame.id X.State := rfl
@[simp] theorem id_addr (X : CFrag M) (a : X.Addr) : Hom.addr (𝟙 X) a = a := rfl
@[simp] theorem comp_reindex {X Y Z : CFrag M} (f : X ⟶ Y) (g : Y ⟶ Z) (k : Z.Inst) :
    Hom.reindex (f ≫ g) k = f.reindex (g.reindex k) := rfl
@[simp] theorem comp_frame {X Y Z : CFrag M} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.frame (f ≫ g) = g.frame.comp f.frame := rfl
@[simp] theorem comp_addr {X Y Z : CFrag M} (f : X ⟶ Y) (g : Y ⟶ Z) (a : X.Addr) :
    Hom.addr (f ≫ g) a = g.addr (f.addr a) := rfl

end CFrag

/-- Address-aware fragments whose arrows map addresses by equivalences. -/
def CFragIso (M : Type u → Type u) : Type (u + 1) := CFrag M

namespace CFragIso

/-- An arrow of `CFrag` whose address map is an equivalence. -/
@[ext]
structure Hom (X Y : CFrag M) where
  /-- Contravariant on instruction ids. -/
  reindex : Y.Inst → X.Inst
  /-- The registers of `X` inside the state of `Y`. -/
  frame : RegisterFrame Y.State X.State
  /-- An equivalence of addresses. -/
  addr : X.Addr ≃ Y.Addr
  /-- As in `CFrag.Hom`. -/
  sem_eq : ∀ j s, Y.sem j s = CFrag.outMap frame addr s <$> X.sem (reindex j) (frame.get s)

/-- The underlying `CFrag` arrow. -/
def Hom.toHom {X Y : CFrag M} (f : Hom X Y) : X ⟶ Y := ⟨f.reindex, f.frame, f.addr, f.sem_eq⟩

instance : Category (CFragIso M) where
  Hom X Y := Hom (M := M) X Y
  id X := ⟨fun j => j, RegisterFrame.id _, Equiv.refl _, (CFrag.Hom.id (M := M) X).sem_eq⟩
  comp f g := ⟨fun k => f.reindex (g.reindex k), g.frame.comp f.frame, f.addr.trans g.addr,
    (CFrag.Hom.comp f.toHom g.toHom).sem_eq⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Forget that address maps are equivalences. -/
def toCFrag : CFragIso M ⥤ CFrag M where
  obj X := X
  map f := Hom.toHom f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The frame of the reified state: registers through the frame, the address through the
inverse equivalence. -/
def reifyFrame {S R A B : Type u} (frame : RegisterFrame S R) (addr : A ≃ B) :
    RegisterFrame (S × B) (R × A) where
  get p := (frame.get p.1, addr.symm p.2)
  put p q := (frame.put p.1 q.1, addr q.2)
  get_put p q := by simp [frame.get_put]
  put_get p := by simp [frame.put_get]
  put_put p q q' := by simp [frame.put_put]

/-- The reified arrow. -/
def reifyMap {X Y : CFragIso M} (f : X ⟶ Y) :
    CFrag.reifyObj (M := M) X ⟶ CFrag.reifyObj (M := M) Y where
  reindex := f.reindex
  frame := reifyFrame f.frame f.addr
  sem_eq j := funext fun p => f.sem_eq j p.1

/-- **Reify the address as a register**, functorially on equivalences of addresses. -/
def reify : CFragIso M ⥤ Frag M where
  obj X := CFrag.reifyObj (M := M) X
  map := reifyMap
  map_id _ := rfl
  map_comp _ _ := rfl

end CFragIso

end Silmaril.Machine.RegisterFragment
