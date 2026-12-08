module

public import Silmaril.Machine.RegisterFrame.Thms
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Data.Finmap
public import Mathlib.Logic.Equiv.Fintype

/-!
# Finite named register layouts

ISA-neutral and register-only: no memory, no instruction set, no particular names or kinds.

## Layouts and their registers

A **layout** is a finite map `m : Finmap (fun _ : Name => Kind)` from register names to register
kinds. The names and kinds are parameters; a value interpretation `V : Kind → Type u` gives each
kind its values.

* `RegisterLayout.Reg m := {n // n ∈ m}`: the registers of `m`, a finite type
  (`Fintype (Reg m)`, from `m.keys`).
* `RegisterLayout.kind m r`: the kind of a register, read from the layout.
* `RegisterSubset V m := ∀ r : Reg m, V (kind m r)`: register values for the layout, one cell
  per name, each with the values of its kind.

`Finmap` is used rather than a list or a function `Name → Option Kind` because it is finite with
decidable membership, and extensional: two layouts with the same names and kinds are equal
whatever order they were written in.

**Aliases are views, not cells.** A layout lists the storage cells of a fragment. An
architectural alias (a narrower or overlapping view of a register) is not a second name in the
layout: it is a frame `RegisterLayout.view r v` into the one cell `r`, so a write through the
alias can only change that cell, and two aliases of one cell can never disagree.

## Renaming and adding registers

`Rename m m'` is a name-injective, kind-preserving map from the registers of `m` to those of
`m'`. Registers of `m'` outside its image (`¬ f.InImage r'`) are the **added** registers.
`Rename.ofNames` builds one from a map of names whose conditions are decidable. Renames compose
strictly; `Layout Name Kind` (a layout wrapped as an object) is a category with them as arrows.

## Frames

`RegisterLayout.frame V f : RegisterFrame (RegisterSubset V m') (RegisterSubset V m)` is the
generic `RegisterFrame.subset` of the image of `f`, followed by the equivalence of the image with
the registers of `m` (re-keyed by `f` and transported along `kind_eq`). Its untouched part is
exactly the added registers. `RegisterLayout.cell V m r` is the frame of a single register.
Functoriality (`frame_id`, `frame_comp`) and the selection and update laws are in
`RegisterLayout/Thms.lean`.
-/

@[expose] public section

namespace Silmaril.Machine

universe u v w

/-- The registers of a finite named layout `m`: its names. -/
abbrev RegisterLayout.Reg {Name : Type u} {Kind : Type w} (m : Finmap (fun _ : Name => Kind)) :
    Type u :=
  {n : Name // n ∈ m}

namespace RegisterLayout

variable {Name : Type u} {Kind : Type w}

/-- A layout has finitely many registers. -/
instance (m : Finmap (fun _ : Name => Kind)) : Fintype (Reg m) :=
  Fintype.subtype m.keys fun _ => Finmap.mem_keys

variable [DecidableEq Name]

/-- The kind of a register of the layout. -/
def kind (m : Finmap (fun _ : Name => Kind)) (r : Reg m) : Kind :=
  (m.lookup r.1).get (Finmap.lookup_isSome.2 r.2)

end RegisterLayout

/-- **Register values of a finite named typed layout**: one cell for each name of `m`, holding a
value of that register's kind. -/
abbrev RegisterSubset {Name : Type u} {Kind : Type w} [DecidableEq Name] (V : Kind → Type v)
    (m : Finmap (fun _ : Name => Kind)) : Type (max u v) :=
  ∀ r : RegisterLayout.Reg m, V (RegisterLayout.kind m r)

namespace RegisterLayout

variable {Name : Type u} {Kind : Type w} [DecidableEq Name]

/-! ## Renaming and adding registers -/

/-- A name-injective, kind-preserving renaming of the registers of `m` into `m'`. Registers of
`m'` outside its image are added. -/
@[ext]
structure Rename (m m' : Finmap (fun _ : Name => Kind)) where
  /-- Where each register of `m` goes. -/
  toFun : Reg m → Reg m'
  /-- Distinct registers stay distinct. -/
  injective : Function.Injective toFun
  /-- Kinds are kept. -/
  kind_eq : ∀ r, kind m' (toFun r) = kind m r

namespace Rename

variable {m m' m'' : Finmap (fun _ : Name => Kind)}

instance : CoeFun (Rename m m') (fun _ => Reg m → Reg m') := ⟨Rename.toFun⟩

/-- Every register stays where it is. -/
protected def id (m : Finmap (fun _ : Name => Kind)) : Rename m m :=
  ⟨fun r => r, fun _ _ h => h, fun _ => rfl⟩

/-- Rename, then rename again. -/
def comp (f : Rename m m') (g : Rename m' m'') : Rename m m'' :=
  ⟨fun r => g (f r), g.injective.comp f.injective, fun r => (g.kind_eq _).trans (f.kind_eq r)⟩

/-- A renaming from a map of names: every register of `m` is sent to a register of `m'` with the
same kind, and no two registers of `m` to the same name. For concrete layouts both conditions
are decidable. -/
def ofNames {m m' : Finmap (fun _ : Name => Kind)} (g : Name → Name)
    (hkind : ∀ r : Reg m, m'.lookup (g r.1) = m.lookup r.1)
    (hinj : ∀ a b : Reg m, g a.1 = g b.1 → a = b) : Rename m m' where
  toFun r := ⟨g r.1, Finmap.lookup_isSome.1 ((hkind r).symm ▸ Finmap.lookup_isSome.2 r.2)⟩
  injective a b h := hinj a b (congrArg Subtype.val h)
  kind_eq r := by simp only [kind, hkind r]

/-- The renaming as an embedding. -/
def embedding (f : Rename m m') : Reg m ↪ Reg m' := ⟨f.toFun, f.injective⟩

/-- The registers of `m'` that are renamed registers of `m`; the others are added. -/
def InImage (f : Rename m m') (r' : Reg m') : Prop := ∃ r, f r = r'

instance (f : Rename m m') : DecidablePred f.InImage := fun _ =>
  inferInstanceAs (Decidable (∃ _, _ = _))

/-- The values of the image of `f` are the values of `m`: re-keyed along `f` (Mathlib's
`Function.Embedding.toEquivRange`) and transported along `kind_eq`. -/
def imageEquiv (V : Kind → Type v) (f : Rename m m') :
    (∀ r' : {r' // f.InImage r'}, V (kind m' r'.1)) ≃ RegisterSubset V m :=
  (Equiv.piCongrLeft (fun r' : Set.range f.embedding => V (kind m' r'.1))
    f.embedding.toEquivRange).symm.trans
    (Equiv.piCongrRight fun r => Equiv.cast (congrArg V (f.kind_eq r)))

end Rename

/-- A layout as an object of the category of layouts and renamings. -/
structure Layout (Name : Type u) (Kind : Type w) where
  /-- The names and kinds of the registers. -/
  regs : Finmap (fun _ : Name => Kind)

open CategoryTheory in
/-- **The category of layouts**: arrows are name-injective, kind-preserving renamings, which may
add registers. The laws hold by definition. -/
instance : Category.{u} (Layout Name Kind) where
  Hom X Y := Rename X.regs Y.regs
  id X := Rename.id X.regs
  comp f g := f.comp g
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-! ## Frames -/

/-- A frame through an equivalence: nothing is untouched. -/
def isoFrame {S : Type u} {R : Type v} (e : S ≃ R) : RegisterFrame S R :=
  RegisterFrame.ofEquiv (e.trans (Equiv.prodPUnit.{0} R).symm)

variable (V : Kind → Type v)

/-- **The frame of a renaming**: the registers of `m` inside the registers of `m'`, as the
register-file subset of the image of `f` (`RegisterFrame.subset`) followed by `imageEquiv`.
The added registers are the untouched rest. -/
def frame {m m' : Finmap (fun _ : Name => Kind)} (f : Rename m m') :
    RegisterFrame (RegisterSubset V m') (RegisterSubset V m) :=
  (RegisterFrame.subset (fun r' => V (kind m' r')) f.InImage).comp
    (isoFrame (f.imageEquiv V))

/-- **Selection and update of one register**: the frame of the single cell `r`. -/
def cell (m : Finmap (fun _ : Name => Kind)) (r : Reg m) :
    RegisterFrame (RegisterSubset V m) (V (kind m r)) where
  get x := x r
  put x a := Function.update x r a
  get_put _ _ := Function.update_self _ _ _
  put_get x := Function.update_eq_self r x
  put_put _ _ _ := Function.update_idem _ _ _

/-- An alias: a view `v` of the value of one cell `r`. A write through the alias changes only
that cell. -/
def view {W : Type v} (m : Finmap (fun _ : Name => Kind)) (r : Reg m)
    (v : RegisterFrame (V (kind m r)) W) : RegisterFrame (RegisterSubset V m) W :=
  (cell V m r).comp v

end RegisterLayout
end Silmaril.Machine
