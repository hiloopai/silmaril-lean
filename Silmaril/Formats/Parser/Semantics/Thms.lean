module

public import Silmaril.Formats.Parser.Semantics.Defs
public import Silmaril.Formats.Parser.Relation.Laws
public import Silmaril.Formats.Parser.CST.Thms
public import Silmaril.Formats.Parser.Erasure.Thms

@[expose] public section

namespace Silmaril.Formats.Parser

open CategoryTheory

universe u

namespace SemParser

abbrev BytesObj := Obj.{u}
abbrev StringObj := Obj.{u}
abbrev NatObj := Obj.{u}

def taggedCar (X : Obj.{u}) : Obj.{u} where
  Car := ParseAST.TaggedCar X.rel
  AST := X.AST
  Sem := X.Sem
  rel := ParseAST.tagged X.rel
  denote := X.denote

theorem taggedCar_total (X : Obj.{u}) : ParseAST.Total (taggedCar X).rel :=
  ParseAST.tagged_total X.rel

theorem forget_obj (X : Obj.{u}) : forget.obj X = ⟨X.Car, X.AST, X.rel⟩ := rfl

theorem forget_map (X Y : Obj.{u}) (f : X ⟶ Y) :
    (forget.map f).carrier = f.carrier ∧ (forget.map f).ast = f.ast := ⟨rfl, rfl⟩

end SemParser

namespace SemCSTParser

theorem forget_obj (X : Obj.{u}) : forget.obj X =
    ⟨X.Car, X.AST, ⟨X.Cst, X.yield, X.ast⟩⟩ := rfl

theorem forget_map (X Y : Obj.{u}) (f : X ⟶ Y) :
    (forget.map f).src = f.carrier ∧ (forget.map f).ast = f.ast := ⟨rfl, rfl⟩

/-! ## Semantic fixed-endpoint erasure and its canonical right adjoint -/

structure RelObj (Car AST Sem : Type u) where
  rel : ParseAST Car AST
  denote : AST → Sem

@[ext] structure RelObj.Hom (Car AST Sem : Type u)
    (X Y : RelObj Car AST Sem) where
  preserves : ∀ ⦃car ast⦄, X.rel car ast → Y.rel car ast
  marker : PUnit

instance relCategory (Car AST Sem : Type u) : Category (RelObj Car AST Sem) where
  Hom := RelObj.Hom Car AST Sem
  id _ := ⟨fun _ _ h => h, ⟨⟩⟩
  comp f g := ⟨fun _ _ h => g.preserves (f.preserves h), ⟨⟩⟩

structure CstObj (Car AST Sem : Type u) where
  cst : ParseCST Car AST
  denote : AST → Sem

@[ext] structure CstObj.Hom (Car AST Sem : Type u)
    (X Y : CstObj Car AST Sem) where
  map : X.cst.Cst → Y.cst.Cst
  yield_map : ∀ c, Y.cst.yield (map c) = X.cst.yield c
  ast_map : ∀ c, Y.cst.ast (map c) = X.cst.ast c

instance cstCategory (Car AST Sem : Type u) : Category (CstObj Car AST Sem) where
  Hom := CstObj.Hom Car AST Sem
  id _ := ⟨id, fun _ => rfl, fun _ => rfl⟩
  comp f g := ⟨g.map ∘ f.map, fun c => (g.yield_map _).trans (f.yield_map c),
    fun c => (g.ast_map _).trans (f.ast_map c)⟩

def CstObj.toParseCST (Car AST Sem : Type u) (X : CstObj Car AST Sem) : ParseCST Car AST := X.cst

def RelObj.toFixedAST (Car AST Sem : Type u) (X : RelObj Car AST Sem) : FixedAST Car AST := FixedAST.of X.rel

def erase (Car AST Sem : Type u) : CstObj Car AST Sem ⥤ RelObj Car AST Sem where
  obj X := ⟨ParseCST.support X.cst, X.denote⟩
  map {X Y} f :=
    let g : X.cst ⟶ Y.cst := ⟨f.map, f.yield_map, f.ast_map⟩
    ⟨ParseCST.support_mono g, ⟨⟩⟩

def canonical (Car AST Sem : Type u) : RelObj Car AST Sem ⥤ CstObj Car AST Sem where
  obj X := ⟨ParseCST.ofRel X.rel, X.denote⟩
  map {X Y} f :=
    let g : ParseCST.ofRel X.rel ⟶ ParseCST.ofRel Y.rel := ParseCST.ofRelMap f.preserves
    ⟨g.map, g.yield_map, g.ast_map⟩

variable {Car AST Sem : Type u}

def cstHomOfParse {X Y : CstObj Car AST Sem}
    (f : X.cst ⟶ Y.cst) : X ⟶ Y := ⟨f.map, f.yield_map, f.ast_map⟩

def parseHomOfCst {X Y : CstObj Car AST Sem}
    (f : X ⟶ Y) : X.cst ⟶ Y.cst := ⟨f.map, f.yield_map, f.ast_map⟩

def relHomOfFixed {X Y : RelObj Car AST Sem}
    (f : RelObj.toFixedAST Car AST Sem X ⟶ RelObj.toFixedAST Car AST Sem Y) : X ⟶ Y :=
  ⟨leOfHom f, ⟨⟩⟩

def fixedHomOfRel {X Y : RelObj Car AST Sem}
    (f : X ⟶ Y) : RelObj.toFixedAST Car AST Sem X ⟶ RelObj.toFixedAST Car AST Sem Y :=
  homOfLE f.preserves

/-! The semantic hom-set correspondence is exposed as an explicit equivalence.
It deliberately remains a hom-set API rather than a second `Adjunction`: the
nonsemantic `ParseCST.eraseASTAdj` already packages the naturality and triangle
laws, and this adapter reuses its hom equivalence. -/
def eraseCanonicalHomEquiv (X : CstObj Car AST Sem) (R : RelObj Car AST Sem) :
    ((erase Car AST Sem).obj X ⟶ R) ≃ (X ⟶ (canonical Car AST Sem).obj R) where
  toFun h :=
    let g := (ParseCST.eraseASTAdj Car AST).homEquiv X.cst
      (RelObj.toFixedAST Car AST Sem R)
      (fixedHomOfRel h)
    ⟨g.map, g.yield_map, g.ast_map⟩
  invFun f :=
    let g := (ParseCST.eraseASTAdj Car AST).homEquiv X.cst
      (RelObj.toFixedAST Car AST Sem R)
      |>.symm (parseHomOfCst f)
    relHomOfFixed g
  left_inv _ := rfl
  right_inv f := by
    let e := ParseCST.eraseASTAdj Car AST
    let base : X.cst ⟶ ParseCST.ofRel R.rel :=
      e.homEquiv X.cst (RelObj.toFixedAST Car AST Sem R)
        ((e.homEquiv X.cst
          (RelObj.toFixedAST Car AST Sem R)).symm (parseHomOfCst f))
    have hb : base = parseHomOfCst f := by
      exact e.homEquiv X.cst (RelObj.toFixedAST Car AST Sem R) |>.apply_symm_apply _
    apply CstObj.Hom.ext
    exact congrArg ParseCST.Hom.map hb

theorem erase_obj_canonical (R : RelObj Car AST Sem) :
    (erase Car AST Sem).obj ((canonical Car AST Sem).obj R) = R := by
  cases R with
  | mk rel denote =>
    change RelObj.mk (ParseCST.support (ParseCST.ofRel rel)) denote = RelObj.mk rel denote
    congr 1
    exact ParseCST.support_ofRel rel

end SemCSTParser

end Silmaril.Formats.Parser
