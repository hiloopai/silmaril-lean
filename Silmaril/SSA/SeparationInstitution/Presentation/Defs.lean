module

public import Silmaril.Logic.Separation.Thms

/-!
# Presentations of concurrent triples

Assertion formulas, entailments and resource algebras come from Silmaril's
separation institution. Program names may be implemented by compound terms.
The semantic judgment is a parameter, so presentations can also name code
whose control, nominal support and proof rules are external to this module.
-/

@[expose] public section

namespace Silmaril.SSA.SeparationInstitution

open CategoryTheory Silmaril.Logic

/-- These sorts are fixed when varying signatures. Empty operator sorts
allow an external language to supply its terms directly as program names. -/
structure Vocabulary where
  Shared : Type
  Exit : Type
  Constant : Type
  Binary : Type

structure Signature (V : Vocabulary) where
  assertions : Separation.Signature
  Name : Type

variable {V : Vocabulary} {A B C : Signature V}

inductive Term (A : Signature V) where
  | name : A.Name → Term A
  | const : V.Constant → Term A
  | app : V.Binary → Term A → Term A → Term A

def Term.subst (f : A.Name → Term B) : Term A → Term B
  | .name n => f n
  | .const k => .const k
  | .app b x y => .app b (x.subst f) (y.subst f)

theorem Term.subst_id (t : Term A) : t.subst Term.name = t := by
  induction t <;> simp_all only [subst]

theorem Term.subst_comp (t : Term A) (f : A.Name → Term B) (g : B.Name → Term C) :
    t.subst (fun n => (f n).subst g) = (t.subst f).subst g := by
  induction t <;> simp_all only [subst]

/-- Rename assertion atoms and give implementations for program names. -/
@[ext] structure Translation (A B : Signature V) where
  predicates : A.assertions ⟶ B.assertions
  programs : A.Name → Term B

instance : Category (Signature V) where
  Hom := Translation
  id A := ⟨𝟙 A.assertions, Term.name⟩
  comp f g := ⟨f.predicates ≫ g.predicates, fun n => (f.programs n).subst g.programs⟩
  id_comp _ := rfl
  comp_id f := Translation.ext rfl (funext fun n => (f.programs n).subst_id)
  assoc f g h := Translation.ext rfl
    (funext fun n => ((f.programs n).subst_comp g.programs h.programs).symm)

/-- Data only. There is no assumption that programs validate any rules. -/
structure Semantics (V : Vocabulary) where
  World : Type 1
  resource : World → Separation.Resource
  Code : World → Type 1
  const : (w : World) → V.Constant → Code w
  app : (w : World) → V.Binary → Code w → Code w → Code w
  valid : (w : World) → Code w → (V.Shared → Set (resource w).carrier) →
    Set (resource w).carrier → (V.Exit → Set (resource w).carrier) → Prop

structure Model (D : Semantics V) (A : Signature V) where
  world : D.World
  atom : A.assertions.Atom → Set (D.resource world).carrier
  program : A.Name → D.Code world

variable {D : Semantics V}

/-- No morphisms between distinct interpretations are required. -/
instance : Category (Model D A) where
  Hom M N := PLift (M = N)
  id _ := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩

def Model.base (M : Model D A) : Separation.Model A.assertions :=
  ⟨D.resource M.world, M.atom⟩

def Term.eval (M : Model D A) : Term A → D.Code M.world
  | .name n => M.program n
  | .const k => D.const M.world k
  | .app b x y => D.app M.world b (x.eval M) (y.eval M)

def reduct (f : A ⟶ B) (M : Model D B) : Model D A where
  world := M.world
  atom := M.atom ∘ f.predicates
  program n := (f.programs n).eval M

def reductFunctor (D : Semantics V) (f : A ⟶ B) : Model D B ⥤ Model D A where
  obj := reduct f
  map h := ⟨congrArg (reduct f) h.down⟩

abbrev Formula (A : Signature V) := Separation.Assertion A.assertions

inductive Sentence (A : Signature V) where
  | entails : Separation.BaseSentence A.assertions → Sentence A
  | triple : (V.Shared → Formula A) → Formula A → Term A → (V.Exit → Formula A) → Sentence A

def Sentence.map (f : A ⟶ B) : Sentence A → Sentence B
  | .entails e => .entails (e.map f.predicates)
  | .triple i p t q => .triple (fun s => (i s).map f.predicates) (p.map f.predicates)
      (t.subst f.programs) (fun x => (q x).map f.predicates)

def Sentence.Satisfies (M : Model D A) : Sentence A → Prop
  | .entails e => e.Satisfies M.base
  | .triple i p t q => D.valid M.world (t.eval M)
      (fun s => (i s).denote M.base) (p.denote M.base) (fun x => (q x).denote M.base)

/-- Name *all* subsets of a resource carrier. The program index is small
even when the semantic code type is large. -/
def semanticSignature (V : Vocabulary) (R : Separation.Resource) (N : Type) : Signature V :=
  ⟨⟨Set R.carrier⟩, N⟩

def semanticModel (D : Semantics V) (w : D.World) {N : Type} (code : N → D.Code w) :
    Model D (semanticSignature V (D.resource w) N) :=
  ⟨w, id, code⟩

/-- Every model is a reduct of a model with all semantic predicates named. -/
def Model.namePredicates (M : Model D A) :
    A ⟶ semanticSignature V (D.resource M.world) A.Name :=
  ⟨M.atom, fun n => .name n⟩

/-- Embedding of the original separation signatures, with no program names. -/
def liftSign (V : Vocabulary) : Separation.Signature ⥤ Signature V where
  obj A := ⟨A, Empty⟩
  map f := ⟨f, Empty.elim⟩
  map_id _ := Translation.ext rfl (funext fun n => n.elim)
  map_comp _ _ := Translation.ext rfl (funext fun n => n.elim)

def forgetPrograms (D : Semantics V) (A : Signature V) :
    Model D A ⥤ Separation.Model A.assertions where
  obj := Model.base
  map h := eqToHom (congrArg Model.base h.down)

end Silmaril.SSA.SeparationInstitution
