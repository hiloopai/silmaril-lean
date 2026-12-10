module

public import Silmaril.Logic.Institution.Grothendieck.Basic
public import Silmaril.Logic.Institution.Pi.Defs

@[expose] public section

/-! # Grothendieck construction for logics with deduction -/

namespace Silmaril.Logic.Institution

open CategoryTheory Metatheory

universe a b u v w m n x y

namespace Metatheory.LogicalSystem

variable {S : Type u} [Category.{v} S] (L : LogicalSystem.{u, v, w, m, n} S)

/-- The π-institution of the given calculus. -/
def pi : PiCoIns.{u, v, w} := ⟨S, L.entailmentSystem⟩

/-- Soundness gives the identity translation from proof to model consequence. -/
def soundComparison (h : L.Sound) : Diagram.CoHom L.pi (semanticPi L.toInst) where
  Φ := 𝟭 _
  ρ :=
    { app s := ⟨id, fun d M hm => h s _ _ d M (fun φ hφ => hm φ ⟨φ, hφ, rfl⟩)⟩
      naturality _ _ _ := ER.hom_ext rfl }

namespace CoHom

variable {T : Type x} [Category.{y} T] {U : Type a} [Category.{b} U]
  {A : LogicalSystem.{u, v, w, m, n} S} {B : LogicalSystem.{x, y, w, m, n} T}
  {C : LogicalSystem.{a, b, w, m, n} U}

def toPi (f : CoHom A B) : Diagram.CoHom A.pi B.pi :=
  ⟨f.Φ, f.entailmentCoHom⟩

def id (L : LogicalSystem.{u, v, w, m, n} S) : CoHom L L where
  Φ := 𝟭 S
  ρ := (Inst.CoHom.id L.toInst).ρ
  map_derives s _ _ d := (𝟙 (L.er s) : L.er s ⟶ L.er s).map_derives d

def comp (f : CoHom A B) (g : CoHom B C) : CoHom A C where
  Φ := f.Φ ⋙ g.Φ
  ρ := (f.toInstCoHom.comp g.toInstCoHom).ρ
  map_derives s _ _ d := (f.entailmentCoHom.app s ≫ g.entailmentCoHom.app (f.Φ.obj s)).map_derives d

theorem ext {f g : CoHom A B} (h : f.toInstCoHom = g.toInstCoHom) : f = g := by
  cases f; cases g; cases h; rfl

end CoHom
end Metatheory.LogicalSystem

/-- A diagram of logics. Coherence need only be checked on the underlying
comorphisms, since preservation of deduction is a proposition. -/
structure IndexedLogic (Ind : Type a) [Category.{b} Ind] where
  Sign : Ind → Type u
  [cat : ∀ i, Category.{v} (Sign i)]
  component : ∀ i, LogicalSystem.{u, v, w, m, n} (Sign i)
  map : ∀ {i j}, (i ⟶ j) → LogicalSystem.CoHom (component i) (component j)
  map_id : ∀ i, (map (𝟙 i)).toInstCoHom = Inst.CoHom.id (component i).toInst
  map_comp : ∀ {i j k} (f : i ⟶ j) (g : j ⟶ k),
    (map (f ≫ g)).toInstCoHom = (map f).toInstCoHom.comp (map g).toInstCoHom

attribute [instance] IndexedLogic.cat

namespace IndexedLogic

variable {Ind : Type a} [Category.{b} Ind] (L : IndexedLogic.{a, b, u, v, w, m, n} Ind)

/-- Forget deduction to obtain the existing indexed coinstitution. -/
def institutions : Ind ⥤ CoIns.{u, v, w, m, n} where
  obj i := (L.component i).toInst
  map d := (L.map d).toInstCoHom
  map_id := L.map_id
  map_comp := L.map_comp

/-- Keep the same diagram of translations, now on proof consequence. -/
def piFamily : Ind ⥤ PiCoIns.{u, v, w} where
  obj i := (L.component i).pi
  map d := (L.map d).toPi
  map_id i := congrArg LogicalSystem.CoHom.toPi
    (LogicalSystem.CoHom.ext (g := .id _) (L.map_id i))
  map_comp f g := congrArg LogicalSystem.CoHom.toPi
    (LogicalSystem.CoHom.ext (g := (L.map f).comp (L.map g)) (L.map_comp f g))

/-- Soundness is natural in changes of logic as well as changes of signature. -/
def comparisons (h : ∀ i, (L.component i).Sound) :
    L.piFamily ⟶ L.institutions ⋙ semanticPiFunctor where
  app i := (L.component i).soundComparison (h i)
  naturality _ _ _ := rfl

/-- Only the signature category changes. At a total signature, deduction is
exactly deduction in the indicated component. -/
def flat : LogicalSystem (IndexedCoInst.FlatSig L.institutions) where
  I := IndexedCoInst.flat L.institutions
  Derives X := (L.component X.base).Derives X.fiber
  refl X := (L.component X.base).refl X.fiber
  mono X := (L.component X.base).mono X.fiber
  trans X := (L.component X.base).trans X.fiber
  map_derives {X Y} f {_ _} d :=
    ((L.map f.base).entailmentCoHom.app X.fiber ≫
      (L.component Y.base).entailmentSystem.map f.fiber).map_derives d

/-- Include one component by identity corridors. -/
def ι (i : Ind) : LogicalSystem.CoHom (L.component i) L.flat where
  Φ := (IndexedCoInst.ι L.institutions i).Φ
  ρ := (IndexedCoInst.ι L.institutions i).ρ
  map_derives S _ _ d := (L.component i).mono S (fun φ h => ⟨φ, h, rfl⟩) d

variable {J : Type x} [Category.{y} J] (G : J ⥤ Ind)

/-- Restrict or reindex the diagram of logics. -/
def reindex : IndexedLogic.{x, y, u, v, w, m, n} J where
  Sign j := L.Sign (G.obj j)
  component j := L.component (G.obj j)
  map d := L.map (G.map d)
  map_id j := (G ⋙ L.institutions).map_id j
  map_comp d e := (G ⋙ L.institutions).map_comp d e

/-- Change the index of a total signature, retaining its room and calculus. -/
def pre : LogicalSystem.CoHom (L.reindex G).flat L.flat where
  Φ := Grothendieck.pre (IndexedCoInst.sign L.institutions) G
  ρ := 𝟙 _
  map_derives X _ _ d := (L.reindex G).flat.mono X (fun φ h => ⟨φ, h, rfl⟩) d

end IndexedLogic
end Silmaril.Logic.Institution
