module

public import Silmaril.Calculi.Forth.TypedInstitution.Programs.Defs
import Silmaril.Proofs.Calculi.Forth.TypedInstitution.Programs.Transport

@[expose] public section
namespace Silmaril.Calculi.Forth.TypedInstitution

open CategoryTheory Typed

variable {T : Type} {X Y Z : Signature T} {k : Fragment} {i j o : Shape T}

theorem Signature.map_typed (f : X ⟶ Y) {ws} (p : HasType X.spec X.calls ws i o) :
    Nonempty (HasType Y.spec Y.calls (Alphabet.mapCode f.map ws) i o) :=
  Proofs.Calculi.Forth.TypedInstitution.typed f p

theorem Signature.map_finite (f : X ⟶ Y) {ws} (p : Finite X.spec X.bodies ws i o) :
    Nonempty (Finite Y.spec Y.bodies (Alphabet.mapCode f.map ws) i o) :=
  Proofs.Calculi.Forth.TypedInstitution.finite f p

def Arrow.skip (i : Shape T) : Arrow k X i i :=
  ⟨[], ⟨.nil⟩, fun _ => ⟨.skip⟩⟩

def Arrow.seq (a : Arrow k X i j) (b : Arrow k X j o) : Arrow k X i o :=
  ⟨a.code ++ b.code, a.typed.elim fun p => b.typed.map (HasType.seq p),
    fun h => (a.expands h).elim fun p => (b.expands h).map (Finite.seq p)⟩

instance : Category (Programs k X) where
  Hom a b := Arrow k X a.shape b.shape
  id a := Arrow.skip a.shape
  comp := Arrow.seq
  id_comp _ := Arrow.ext rfl
  comp_id f := Arrow.ext (List.append_nil f.code)
  assoc f g h := Arrow.ext (List.append_assoc f.code g.code h.code)

abbrev Arrow.hom (a : Arrow k X i o) : (⟨i⟩ : Programs k X) ⟶ ⟨o⟩ := a

def Arrow.map (f : X ⟶ Y) (a : Arrow k X i o) : Arrow k Y i o :=
  ⟨Alphabet.mapCode f.map a.code, a.typed.elim (Signature.map_typed f),
    fun h => (a.expands h).elim (Signature.map_finite f)⟩

@[simp] theorem Arrow.map_id (a : Arrow k X i o) : a.map (𝟙 X) = a :=
  Arrow.ext (Alphabet.mapCode_id _)

theorem Arrow.map_comp (f : X ⟶ Y) (g : Y ⟶ Z) (a : Arrow k X i o) :
    a.map (f ≫ g) = (a.map f).map g :=
  Arrow.ext (Alphabet.mapCode_comp _ _ _)

def rename (k : Fragment) (f : X ⟶ Y) : Programs k X ⥤ Programs k Y where
  obj a := ⟨a.shape⟩
  map := Arrow.map f
  map_id _ := Arrow.ext rfl
  map_comp a b := Arrow.ext (Alphabet.mapCode_append f.map a.code b.code)

theorem rename_id (k : Fragment) (X : Signature T) : rename k (𝟙 X) = 𝟭 (Programs k X) :=
  Functor.hext (fun _ => rfl) (fun _ _ a => heq_of_eq (Arrow.map_id a))

theorem rename_comp (k : Fragment) (f : X ⟶ Y) (g : Y ⟶ Z) :
    rename k (f ≫ g) = rename k f ⋙ rename k g :=
  Functor.hext (fun _ => rfl) (fun _ _ a => heq_of_eq (Arrow.map_comp f g a))

def categories (k : Fragment) (T : Type) : Signature T ⥤ Cat.{0, 0} where
  obj X := Cat.of (Programs k X)
  map f := (rename k f).toCatHom
  map_id X := congrArg Functor.toCatHom (rename_id k X)
  map_comp f g := congrArg Functor.toCatHom (rename_comp k f g)

/-- Erasure forgets both endpoints but is injective on each hom-set. -/
def erase (k : Fragment) (X : Signature T) : Programs k X ⥤ Institution.Programs X.alphabet where
  obj _ := .stack
  map a := Institution.arrow a.code

instance (k : Fragment) (X : Signature T) : (erase k X).Faithful := ⟨fun eq => Arrow.ext eq⟩

def erasure (k : Fragment) (T : Type) :
    categories k T ⟶ Signature.forget T ⋙ Institution.categories where
  app X := (erase k X).toCatHom
  naturality _ _ _ := rfl

/-- Retain the same code and typing and forget evidence of finite expansion. -/
def generalize (X : Signature T) : Programs .finite X ⥤ Programs .general X where
  obj a := ⟨a.shape⟩
  map := Arrow.include

instance (X : Signature T) : (generalize X).Faithful :=
  ⟨fun eq => Arrow.ext (congrArg (Arrow.code (k := .general)) eq)⟩

def inclusion (T : Type) : categories .finite T ⟶ categories .general T where
  app X := (generalize X).toCatHom
  naturality _ _ _ := rfl

theorem inclusion_erasure (T : Type) : inclusion T ≫ erasure .general T = erasure .finite T := rfl

end Silmaril.Calculi.Forth.TypedInstitution
