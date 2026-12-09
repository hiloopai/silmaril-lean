module

public import Silmaril.Semantics.MaurerUB.Category.Thms
public import Silmaril.Semantics.MaurerMachine.Padding.Thms

/-! Silent and named extensions, with the same memory conventions as the
total constructions. Padding retains operation identities. -/

@[expose] public section

namespace Silmaril.Semantics.MaurerUB

open CategoryTheory
universe u

namespace Computer

variable (C : Computer.{u})

/-- Reuse the core's admissibility and padding constructions. This auxiliary
computer has no operations and makes no choice of a total completion. -/
def memory : MaurerMachine.Computer.{u} :=
  ⟨C.M, C.B, C.S, ∅, C.base_nontrivial, C.splice, C.finiteDiff⟩

abbrev BooleanCell := C.memory.BooleanCell

@[implicit_reducible] def nameAll (r : C.BooleanCell) : Machine.{u} where
  computer := C
  memory_nonempty := ⟨r.cell⟩
  A := C.Op
  interp o := (o, r.cell)
  encode := r.encoding
  encode_injective := r.encoding.injective
  reply_valid _ := r.valid

noncomputable def silent (hm : Nonempty C.M) : Machine.{u} where
  computer := C
  memory_nonempty := hm
  A := PEmpty
  interp a := a.elim
  encode := C.memory.defaultEncoding
  encode_injective := C.memory.defaultEncoding.injective
  reply_valid a := a.elim

variable (b : C.B)

/-- Conjugation on ordinary states, mapping UB to UB. -/
def padded : Computer.{u} where
  M := Option C.M
  B := C.B
  S := C.memory.paddedStates b
  Op := C.Op
  step o s := (C.step o ((C.memory.padState b).symm s)).map (C.memory.padState b)
  base_nontrivial := C.base_nontrivial
  splice := (C.memory.padded b).splice
  finiteDiff := (C.memory.padded b).finiteDiff

def padIso : C ≅ C.padded b where
  hom := ⟨C.memory.padState b, id, fun _ _ => rfl⟩
  inv := ⟨(C.memory.padState b).symm, id, fun o s => by
    change ((C.step o _).map _).map _ = C.step o ((C.memory.padState b).symm s)
    cases C.step o ((C.memory.padState b).symm s) <;> rfl⟩
  hom_inv_id := rfl
  inv_hom_id := Hom.ext (funext (C.memory.padState b).apply_symm_apply) rfl

@[implicit_reducible] noncomputable def extend : Machine.{u} :=
  (C.padded (C.memory.defaultEncoding false)).nameAll
    ⟨C.memory.defaultEncoding, none, fun s => ⟨false, s.property.2⟩⟩

noncomputable def extendIso : C ≅ C.extend.computer := C.padIso (C.memory.defaultEncoding false)

end Computer

abbrev WithMemory := InducedCategory Computer.{u}
  (fun C : {C : Computer.{u} // Nonempty C.M} => C.val)

def memoryEmbedding : MaurerMachine.WithMemory.{u} ⥤ WithMemory.{u} where
  obj C := ⟨Computer.total C.val, C.property⟩
  map f := ⟨Computer.embedding.map f.hom⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def Machine.forgetToMemory : Machine.{u} ⥤ WithMemory.{u} where
  obj H := ⟨H.computer, H.memory_nonempty⟩
  map f := ⟨f.toHom⟩
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable def silentSection : WithMemory.{u} ⥤ Machine.{u} where
  obj C := C.val.silent C.property
  map f := ⟨f.hom, id, fun a => PEmpty.elim a, fun a => PEmpty.elim a⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end Silmaril.Semantics.MaurerUB
