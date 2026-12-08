module

public import Silmaril.Formats.Parser.Category.Defs
public import Silmaril.Formats.Parser.CST.Defs

@[expose] public section

/-!
# Semantic parser categories

The parser categories in this module retain a semantic interpretation of every
AST.  A morphism is a functional parser square together with a map of semantic
values, and its semantic square commutes on every AST.  The CST version also
maps concrete witnesses and commutes with both projections.
-/

namespace Silmaril.Formats.Parser

open CategoryTheory

universe u

namespace SemParser

structure Obj : Type (u + 1) where
  Car : Type u
  AST : Type u
  Sem : Type u
  rel : ParseAST Car AST
  denote : AST → Sem

@[ext] structure Hom (X Y : Obj.{u}) where
  carrier : X.Car → Y.Car
  ast : X.AST → Y.AST
  sem : X.Sem → Y.Sem
  sound : ∀ ⦃car a⦄, X.rel car a → Y.rel (carrier car) (ast a)
  commute : ∀ a, Y.denote (ast a) = sem (X.denote a)

instance : Category Obj where
  Hom := Hom
  id X := ⟨id, id, id, fun _ _ h => h, fun _ => rfl⟩
  comp f g :=
    ⟨g.carrier ∘ f.carrier, g.ast ∘ f.ast, g.sem ∘ f.sem,
      fun _ _ h => g.sound (f.sound h),
      fun ast => (g.commute (f.ast ast)).trans (congrArg g.sem (f.commute ast))⟩

@[simp] theorem comp_carrier {X Y Z : Obj} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).carrier = g.carrier ∘ f.carrier := rfl

@[simp] theorem comp_ast {X Y Z : Obj} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).ast = g.ast ∘ f.ast := rfl

@[simp] theorem comp_sem {X Y Z : Obj} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).sem = g.sem ∘ f.sem := rfl

def forget : Obj.{u} ⥤ ParseAST.Obj.{u, u} where
  obj X := ⟨X.Car, X.AST, X.rel⟩
  map f := ⟨f.carrier, f.ast, f.sound⟩

end SemParser

namespace SemParser

variable (Sem : Type u)

structure FixedSemObj (Sem : Type u) where
  Car : Type u
  AST : Type u
  rel : ParseAST Car AST
  denote : AST → Sem

@[ext] structure FixedSemObj.Hom (X Y : FixedSemObj Sem) where
  carrier : X.Car → Y.Car
  ast : X.AST → Y.AST
  sound : ∀ ⦃car a⦄, X.rel car a → Y.rel (carrier car) (ast a)
  commute : ∀ a, Y.denote (ast a) = X.denote a

instance : Category (FixedSemObj Sem) where
  Hom := FixedSemObj.Hom Sem
  id X := ⟨id, id, fun _ _ h => h, fun _ => rfl⟩
  comp f g := ⟨g.carrier ∘ f.carrier, g.ast ∘ f.ast,
    fun _ _ h => g.sound (f.sound h),
    fun ast => (g.commute (f.ast ast)).trans (f.commute ast)⟩

def fixedSemForget : FixedSemObj Sem ⥤ ParseAST.Obj.{u, u} where
  obj X := ⟨X.Car, X.AST, X.rel⟩
  map f := ⟨f.carrier, f.ast, f.sound⟩

structure FixedCarSemObj (Car Sem : Type u) where
  AST : Type u
  rel : ParseAST Car AST
  denote : AST → Sem

@[ext] structure FixedCarSemObj.Hom (Car Sem : Type u) (X Y : FixedCarSemObj Car Sem) where
  ast : X.AST → Y.AST
  sound : ∀ ⦃car a⦄, X.rel car a → Y.rel car (ast a)
  commute : ∀ a, Y.denote (ast a) = X.denote a

instance (Car Sem : Type u) : Category (FixedCarSemObj Car Sem) where
  Hom := FixedCarSemObj.Hom Car Sem
  id X := ⟨id, fun _ _ h => h, fun _ => rfl⟩
  comp f g := ⟨g.ast ∘ f.ast, fun _ _ h => g.sound (f.sound h),
    fun ast => (g.commute (f.ast ast)).trans (f.commute ast)⟩

def fixedCarSemForget (Car Sem : Type u) : FixedCarSemObj Car Sem ⥤ ParseAST.CarrierObj.{u, u} Car where
  obj X := ⟨X.AST, X.rel⟩
  map f := ⟨f.ast, f.sound⟩

end SemParser

namespace SemCSTParser

structure Obj : Type (u + 1) where
  Car : Type u
  AST : Type u
  Cst : Type u
  Sem : Type u
  yield : Cst → Car
  ast : Cst → AST
  denote : AST → Sem

@[ext] structure Hom (X Y : Obj.{u}) where
  carrier : X.Car → Y.Car
  ast : X.AST → Y.AST
  cst : X.Cst → Y.Cst
  sem : X.Sem → Y.Sem
  yield_comm : ∀ c, Y.yield (cst c) = carrier (X.yield c)
  ast_comm : ∀ c, Y.ast (cst c) = ast (X.ast c)
  sem_comm : ∀ a, Y.denote (ast a) = sem (X.denote a)

instance : Category Obj where
  Hom := Hom
  id X := ⟨id, id, id, id, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  comp f g :=
    ⟨g.carrier ∘ f.carrier, g.ast ∘ f.ast, g.cst ∘ f.cst, g.sem ∘ f.sem,
      fun c => (g.yield_comm (f.cst c)).trans (congrArg g.carrier (f.yield_comm c)),
      fun c => (g.ast_comm (f.cst c)).trans (congrArg g.ast (f.ast_comm c)),
      fun a => (g.sem_comm (f.ast a)).trans (congrArg g.sem (f.sem_comm a))⟩

@[simp] theorem comp_cst {X Y Z : Obj} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).cst = g.cst ∘ f.cst := rfl

def forget : Obj.{u} ⥤ ParseCSTTotal.{u} where
  obj X := ⟨X.Car, X.AST, ⟨X.Cst, X.yield, X.ast⟩⟩
  map f := ⟨f.carrier, f.ast, f.cst, f.yield_comm, f.ast_comm⟩

end SemCSTParser

namespace SemCSTParser

variable (Sem : Type u)

structure FixedSemObj (Sem : Type u) where
  Car : Type u
  AST : Type u
  Cst : Type u
  yield : Cst → Car
  ast : Cst → AST
  denote : AST → Sem

@[ext] structure FixedSemObj.Hom (X Y : FixedSemObj Sem) where
  carrier : X.Car → Y.Car
  ast : X.AST → Y.AST
  cst : X.Cst → Y.Cst
  yield_comm : ∀ c, Y.yield (cst c) = carrier (X.yield c)
  ast_comm : ∀ c, Y.ast (cst c) = ast (X.ast c)
  sem_comm : ∀ a, Y.denote (ast a) = X.denote a

instance : Category (FixedSemObj Sem) where
  Hom := FixedSemObj.Hom Sem
  id X := ⟨id, id, id, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  comp f g :=
    ⟨g.carrier ∘ f.carrier, g.ast ∘ f.ast, g.cst ∘ f.cst,
      fun c => (g.yield_comm (f.cst c)).trans (congrArg g.carrier (f.yield_comm c)),
      fun c => (g.ast_comm (f.cst c)).trans (congrArg g.ast (f.ast_comm c)),
      fun a => (g.sem_comm (f.ast a)).trans (f.sem_comm a)⟩

def fixedSemForget : FixedSemObj Sem ⥤ ParseCSTTotal.{u} where
  obj X := ⟨X.Car, X.AST, ⟨X.Cst, X.yield, X.ast⟩⟩
  map f := ⟨f.carrier, f.ast, f.cst, f.yield_comm, f.ast_comm⟩

structure FixedCarSemObj (Car Sem : Type u) where
  AST : Type u
  Cst : Type u
  yield : Cst → Car
  ast : Cst → AST
  denote : AST → Sem

@[ext] structure FixedCarSemObj.Hom (Car Sem : Type u) (X Y : FixedCarSemObj Car Sem) where
  ast : X.AST → Y.AST
  cst : X.Cst → Y.Cst
  yield_comm : ∀ c, Y.yield (cst c) = X.yield c
  ast_comm : ∀ c, Y.ast (cst c) = ast (X.ast c)
  sem_comm : ∀ a, Y.denote (ast a) = X.denote a

instance (Car Sem : Type u) : Category (FixedCarSemObj Car Sem) where
  Hom := FixedCarSemObj.Hom Car Sem
  id X := ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  comp f g :=
    ⟨g.ast ∘ f.ast, g.cst ∘ f.cst,
      fun c => (g.yield_comm (f.cst c)).trans (f.yield_comm c),
      fun c => (g.ast_comm (f.cst c)).trans (congrArg g.ast (f.ast_comm c)),
      fun a => (g.sem_comm (f.ast a)).trans (f.sem_comm a)⟩

def fixedCarSemForget (Car Sem : Type u) : FixedCarSemObj Car Sem ⥤ ParseCSTOver Car where
  obj X := ⟨X.AST, ⟨X.Cst, X.yield, X.ast⟩⟩
  map f := ⟨f.ast, f.cst, f.yield_comm, f.ast_comm⟩

end SemCSTParser

end Silmaril.Formats.Parser
