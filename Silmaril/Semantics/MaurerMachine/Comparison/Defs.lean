module

public import Silmaril.Semantics.MaurerMachine.Category.Defs
public import Mathlib.CategoryTheory.InducedCategory

/-! Extensions on unchanged memory. -/

@[expose] public section

namespace Silmaril.Semantics.MaurerMachine

open CategoryTheory
universe u

namespace Computer

/-- Two distinct base values, chosen only for constructions that do not
prescribe a particular coding. -/
noncomputable def defaultEncoding (C : Computer.{u}) : Bool ↪ C.B :=
  let h := C.base_nontrivial.exists_pair_ne
  ⟨fun b => cond b h.choose h.choose_spec.choose, by
    intro a b e
    cases a <;> cases b <;> simp_all [h.choose_spec.choose_spec, Ne.symm h.choose_spec.choose_spec]⟩

/-- A reply location whose possible values all lie in the chosen Boolean image. -/
structure BooleanCell (C : Computer.{u}) where
  encoding : Bool ↪ C.B
  cell : C.M
  valid : ∀ s : C.State, ∃ b, s.val cell = encoding b

/-- Use each operation as its own instruction name. -/
def nameAll (C : Computer.{u}) (r : C.BooleanCell) : Machine.{u} where
  computer := C
  memory_nonempty := ⟨r.cell⟩
  A := C.Op
  interp o := (o, r.cell)
  encode := r.encoding
  encode_injective := r.encoding.injective
  reply_valid _ := r.valid

/-- An empty alphabet needs no Boolean cell. -/
noncomputable def silent (C : Computer.{u}) (hm : Nonempty C.M) : Machine.{u} where
  computer := C
  memory_nonempty := hm
  A := PEmpty
  interp a := a.elim
  encode := C.defaultEncoding
  encode_injective := C.defaultEncoding.injective
  reply_valid a := a.elim

end Computer

def Machine.booleanCell (H : Machine.{u}) (a : H.A) : H.computer.BooleanCell :=
  ⟨⟨H.encode, H.encode_injective⟩, H.cell a, H.reply_valid a⟩

/-- The full subcategory where a literal extension of the tuple is possible. -/
abbrev WithMemory := InducedCategory Computer.{u}
  (fun C : {C : Computer.{u} // Nonempty C.M} => C.val)

def Machine.forgetToMemory : Machine.{u} ⥤ WithMemory.{u} where
  obj H := ⟨H.computer, H.memory_nonempty⟩
  map f := ⟨f.toHom⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Extend by the empty alphabet. It never changes the operation set. -/
noncomputable def silentSection : WithMemory.{u} ⥤ Machine.{u} where
  obj C := C.val.silent C.property
  map f := ⟨f.hom, id, fun a => PEmpty.elim a, fun a => PEmpty.elim a⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end Silmaril.Semantics.MaurerMachine
