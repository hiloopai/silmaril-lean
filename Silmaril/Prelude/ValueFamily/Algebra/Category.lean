module

public import Silmaril.Prelude.ValueFamily.Algebra.Equiv
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Types.Basic

/-! Categories of small type families, optionally preserving names and order. -/

@[expose] public section
namespace Silmaril.ValueFamily

open CategoryTheory

/-- The two propositions select independent requirements on objects and arrows. -/
structure Obj (d : Direction) (labels order : Prop) where
  {Dom : Type}
  key : Dom
  [fam : Family.{_,0,0} key]
  names : labels → Labels key
  ord : order → Ordered key

attribute [instance] Obj.fam

namespace Obj

variable {d : Direction} {l o : Prop}

abbrev plain (d : Direction) {A : Type} (F : A) [Family.{_,0,0} F] : Obj d False False :=
  ⟨F, False.elim, False.elim⟩

abbrev fields (d : Direction) {A : Type} (F : A) [Family.{_,0,0} F] [Labels F] [Ordered F] :
    Obj d True True := ⟨F, fun _ => inferInstance, fun _ => inferInstance⟩

abbrev pair (X Y : Obj d l o) : Obj d l o where
  key := Pair X.key Y.key
  names h := letI := X.names h; letI := Y.names h; inferInstance
  ord h := letI := X.ord h; letI := Y.ord h; inferInstance

abbrev nil (d : Direction) (l o : Prop) : Obj d l o :=
  ⟨Nil, fun _ => inferInstance, fun _ => inferInstance⟩

structure Hom (X Y : Obj d l o) where
  map : Map d X.key Y.key
  names : ∀ h : l, letI := X.names h; letI := Y.names h; map.KeepsLabels
  ord : ∀ h : o, letI := X.ord h; letI := Y.ord h; map.KeepsOrder

namespace Hom
variable {W X Y Z : Obj d l o}

theorem ext {f g : Hom X Y} (e : f.map = g.map) : f = g := by cases f; cases g; cases e; rfl

def id (X : Obj d l o) : Hom X X := ⟨Map.id d X.key, fun _ _ => rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩

def comp (g : Hom Y Z) (f : Hom X Y) : Hom X Z where
  map := g.map.comp f.map
  names h :=
    letI := X.names h; letI := Y.names h; letI := Z.names h
    (g.names h).comp (f.names h)
  ord h :=
    letI := X.ord h; letI := Y.ord h; letI := Z.ord h
    (g.ord h).comp (f.ord h)

def pair (f : Hom W X) (g : Hom Y Z) : Hom (W.pair Y) (X.pair Z) where
  map := f.map.pair g.map
  names h :=
    letI := W.names h; letI := X.names h; letI := Y.names h; letI := Z.names h
    (f.names h).pair (g.names h)
  ord h :=
    letI := W.ord h; letI := X.ord h; letI := Y.ord h; letI := Z.ord h
    (f.ord h).pair (g.ord h)

end Hom

instance : Category (Obj d l o) where
  Hom := Hom
  id := Hom.id
  comp f g := g.comp f
  id_comp f := Hom.ext (Map.comp_id f.map)
  comp_id f := Hom.ext (Map.id_comp f.map)
  assoc f g h := Hom.ext (Map.assoc h.map g.map f.map).symm

def forget (d : Direction) (l o : Prop) : Obj d l o ⥤ Obj d False False where
  obj X := plain d X.key
  map f := ⟨f.map, fun h => h.elim, fun h => h.elim⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (forget d l o).Faithful where
  map_injective h := by
    have e := congrArg Hom.map h
    exact Hom.ext e

def payloadFunctor (l o : Prop) : Obj .push l o ⥤ Type where
  obj X := Payload X.key
  map f := TypeCat.ofHom (push f.map)
  map_id _ := rfl
  map_comp _ _ := rfl

def tupleFunctor (l o : Prop) : (Obj .pull l o)ᵒᵖ ⥤ Type where
  obj X := Tuple X.unop.key
  map f := TypeCat.ofHom (pull f.unop.map)
  map_id _ := rfl
  map_comp _ _ := rfl

def associator (X Y Z : Obj d l o) : (X.pair Y).pair Z ≅ X.pair (Y.pair Z) where
  hom := {
    map := Map.assocR d X.key Y.key Z.key
    names _ := by rintro ((s | t) | u) <;> rfl
    ord h :=
      letI := X.ord h; letI := Y.ord h; letI := Z.ord h
      Map.assocR_order }
  inv := {
    map := Map.assocL d X.key Y.key Z.key
    names _ := by rintro (s | (t | u)) <;> rfl
    ord h :=
      letI := X.ord h; letI := Y.ord h; letI := Z.ord h
      Map.assocL_order }
  hom_inv_id := by
    apply Hom.ext; apply Map.ext; rintro ((s | t) | u) <;> cases d <;> rfl
  inv_hom_id := by
    apply Hom.ext; apply Map.ext; rintro (s | (t | u)) <;> cases d <;> rfl

def leftUnitor (X : Obj d l o) : (nil d l o).pair X ≅ X where
  hom := {
    map := Map.dropL d X.key
    names _ := by rintro (e | t); cases e; rfl
    ord _ := ⟨(Nat.zero_add _).symm, by rintro (e | t); cases e; exact (Nat.zero_add _).symm⟩ }
  inv := {
    map := Map.addL d X.key
    names _ _ := rfl
    ord _ := ⟨Nat.zero_add _, fun _ => Nat.zero_add _⟩ }
  hom_inv_id := by
    apply Hom.ext; apply Map.ext; rintro (e | t); cases e; cases d <;> rfl
  inv_hom_id := by apply Hom.ext; cases d <;> rfl

def rightUnitor (X : Obj d l o) : X.pair (nil d l o) ≅ X where
  hom := {
    map := Map.dropR d X.key
    names _ := by rintro (t | e); rfl; cases e
    ord _ := ⟨rfl, by rintro (t | e); rfl; cases e⟩ }
  inv := {
    map := Map.addR d X.key
    names _ _ := rfl
    ord _ := ⟨rfl, fun _ => rfl⟩ }
  hom_inv_id := by
    apply Hom.ext; apply Map.ext; rintro (t | e); cases d <;> rfl; cases e
  inv_hom_id := by apply Hom.ext; cases d <;> rfl

instance : MonoidalCategoryStruct (Obj d l o) where
  tensorObj := pair
  tensorUnit := nil d l o
  tensorHom f g := Hom.pair f g
  whiskerLeft X {_ _} f := (Hom.id X).pair f
  whiskerRight {_ _} f Y := Hom.pair f (Hom.id Y)
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor

instance : MonoidalCategory (Obj d l o) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := by
      intros; apply Hom.ext; apply Map.ext; rintro (s | t) <;> rfl)
    (id_tensorHom := by intros; rfl)
    (tensorHom_id := by intros; rfl)
    (tensorHom_comp_tensorHom := by
      intros; apply Hom.ext; apply Map.ext; rintro (s | t) <;> rfl)
    (associator_naturality := by
      intros; apply Hom.ext; apply Map.ext; rintro ((s | t) | u) <;> cases d <;> rfl)
    (leftUnitor_naturality := by
      intros; apply Hom.ext; apply Map.ext; rintro (e | t); cases e; cases d <;> rfl)
    (rightUnitor_naturality := by
      intros; apply Hom.ext; apply Map.ext; rintro (t | e); cases d <;> rfl; cases e)
    (pentagon := by
      intros; apply Hom.ext; apply Map.ext; rintro (((s | t) | u) | v) <;> cases d <;> rfl)
    (triangle := by
      intros; apply Hom.ext; apply Map.ext; rintro ((s | e) | t)
      · cases d <;> rfl
      · cases e
      · cases d <;> rfl)

end Obj

variable {d : Direction} {A B : Type} {F : A} {G : B} [Family.{_,0,0} F] [Family.{_,0,0} G]

def Map.asPlain (f : Map d F G) : Obj.plain d F ⟶ Obj.plain d G :=
  ⟨f, fun h => h.elim, fun h => h.elim⟩

def Map.asFields [Labels F] [Labels G] [Ordered F] [Ordered G]
    (f : Map d F G) (names : f.KeepsLabels) (order : f.KeepsOrder) :
    Obj.fields d F ⟶ Obj.fields d G := ⟨f, fun _ => names, fun _ => order⟩

end Silmaril.ValueFamily
