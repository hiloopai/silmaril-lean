module

public import Silmaril.Machine.RegisterLayout.Fragment.Thms
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Data.Finset.Lattice.Basic

/-!
# Footprints of a fixed register schema

ISA-neutral and register-only. A **schema** `S : Finmap (fun _ : Name => Kind)` is one fixed
layout: the whole register state `RegisterSubset V S` of a machine. A **footprint** is a set of
the schema's registers, `Footprint S := Finset (Reg S)`. Footprints are ordered by inclusion and
joined by union, with decidable membership. Their kinds always come from `S`, so two footprints
can never disagree about a register's type, and their join needs no side condition. Joining two
arbitrary `Finmap` layouts would need one when the kinds conflict.

A kind's values may be a single cell or a whole bank (`V k = Fin 16 → BitVec 64`, say): a
footprint names cells, and a bank is one cell. To use part of a bank, take a view of that cell
(`RegisterLayout.view`). If an instruction must be framed per bank element, the schema must give
each element its own name.

* `Footprint.Local V F := ∀ r : {r // r ∈ F}, V (kind S r.1)`: the values of the registers of
  `F`, with the schema's kinds (no transport).
* `Footprint.frame V F : RegisterFrame (RegisterSubset V S) (Local V F)`: literally
  `RegisterFrame.subset` of the predicate `· ∈ F`. Everything outside `F` is untouched.
* `Footprint.widen V h : RegisterFrame (Local V G) (Local V F)` for `h : F ≤ G`: the registers
  of `F` inside those of `G`. Its laws (`Footprint/Thms`):
  `(frame V G).comp (widen V h) = frame V F`, `widen_refl`, `widen_trans`.
* `Footprint.widens V : Footprint S ⥤ FrameCat` is that functor, using the preorder category on
  footprints.
* `Footprint.ofList S names`: the registers of `S` whose names are listed. It is computable,
  and its membership is decidable.
-/

@[expose] public section

namespace Silmaril.Machine.RegisterLayout

open CategoryTheory

universe u v w

variable {Name : Type u} {Kind : Type w} [DecidableEq Name]

/-- A footprint: a finite set of registers of the schema `S`. -/
abbrev Footprint (S : Finmap (fun _ : Name => Kind)) : Type u := Finset (Reg S)

namespace Footprint

variable {S : Finmap (fun _ : Name => Kind)}

/-- The registers of `S` whose names are in the list. -/
def ofList (S : Finmap (fun _ : Name => Kind)) (names : List Name) : Footprint S :=
  Finset.univ.filter (·.1 ∈ names)

variable (V : Kind → Type v)

/-- The values of the registers of a footprint, with the kinds of the schema. -/
abbrev Local (F : Footprint S) : Type (max u v) := ∀ r : {r : Reg S // r ∈ F}, V (kind S r.1)

/-- **The frame of a footprint**: the register-file subset of its registers. -/
def frame (F : Footprint S) : RegisterFrame (RegisterSubset V S) (Local V F) :=
  RegisterFrame.subset (fun r => V (kind S r)) (· ∈ F)

/-- **Widening**: the registers of `F` inside the registers of a larger footprint `G`. -/
def widen {F G : Footprint S} (h : F ≤ G) : RegisterFrame (Local V G) (Local V F) where
  get y r := y ⟨r.1, h r.2⟩
  put y z r := if hr : r.1 ∈ F then z ⟨r.1, hr⟩ else y r
  get_put _ _ := funext fun r => by simp [r.2]
  put_get y := funext fun r => by by_cases hr : r.1 ∈ F <;> simp [hr]
  put_put y z z' := funext fun r => by by_cases hr : r.1 ∈ F <;> simp [hr]

/-- Widening to the same footprint frames everything. -/
theorem widen_refl (F : Footprint S) : widen V (le_refl F) = RegisterFrame.id (Local V F) :=
  RegisterFrame.ext rfl (funext fun _ => funext fun _ => funext fun _ => by simp [widen]; rfl)

/-- Widening twice is widening once. -/
theorem widen_trans {F G H : Footprint S} (h₁ : F ≤ G) (h₂ : G ≤ H) :
    widen V (h₁.trans h₂) = (widen V h₂).comp (widen V h₁) :=
  RegisterFrame.ext rfl (funext fun y => funext fun z => funext fun r => by
    by_cases hF : r.1 ∈ F
    · simp [widen, hF, h₁ hF]
    · by_cases hG : r.1 ∈ G <;> simp [widen, hF, hG])

/-- **Footprints to frames**: widening is a functor on the preorder of footprints. -/
def widens (V : Kind → Type u) : Footprint S ⥤ FrameCat.{u} where
  obj F := Local V F
  map f := widen V f.le
  map_id F := widen_refl V F
  map_comp f g := widen_trans V f.le g.le

end Footprint

end Silmaril.Machine.RegisterLayout
