module

public import Silmaril.Calculi.ForspCategory.Thms
public import Mathlib.CategoryTheory.Category.RelCat
public import Mathlib.CategoryTheory.Quotient
import Silmaril.Proofs.Calculi.ForspCategory.Relations

/-! # The untyped program category and its finite-outcome semantics -/

@[expose] public section
namespace Silmaril.Calculi.ForspCategory

open CategoryTheory Forsp ForspTyped

variable {S D P W : Type} {q : S}

/-- The one interface of untyped code. Endomorphisms are actual programs. -/
inductive Programs (q : S) (D P : Type) : Type where
  | store

instance : Category (Programs q D P) where
  Hom _ _ := Program q D P
  id _ := .skip
  comp := Program.seq
  id_comp := Program.skip_seq
  comp_id := Program.seq_skip
  assoc := Program.seq_assoc

abbrev Program.arrow (f : Program q D P) : (Programs.store : Programs q D P) ⟶ .store := f

/-- The two obligations for interpreting these programs in any category,
including one with effectful arrows. -/
def Programs.interpret {C : Type*} [Category* C] (X : C) (eval : Program q D P → (X ⟶ X))
    (empty : eval .skip = 𝟙 X) (append : ∀ f g, eval (f.seq g) = eval f ≫ eval g) :
    Programs q D P ⥤ C where
  obj _ := X
  map := eval
  map_id _ := empty
  map_comp := append

/-- Include exceptional states in the carrier so ordinary relational
composition implements short circuiting. -/
abbrev States (S D P W : Type) : RelCat := Partial.Outcome S D P W

def relation (f : Partial.Transformer S D P W) : States S D P W ⟶ States S D P W :=
  .ofRel {xy | Partial.after f xy.1 xy.2}

theorem relation_pure : relation Partial.pureT = 𝟙 (States S D P W) := by
  apply RelCat.Hom.ext
  apply Set.ext
  rintro ⟨a, b⟩; cases a <;> exact eq_comm

theorem relation_seq (f g : Partial.Transformer S D P W) :
    relation (Partial.seq f g) = relation f ≫ relation g :=
  RelCat.Hom.ext _ _ (Set.ext fun ⟨a, b⟩ => Proofs.after_seq f g a b)

variable [DecidableEq S] (rules : Rules S W) (spec : PrimSpec S D P W)

/-- A functor for every primitive relation, with no totality or determinism premise. -/
def semantics : Programs rules.quote D P ⥤ RelCat :=
  Programs.interpret (States S D P W) (fun f => relation (denote rules spec f))
    relation_pure (fun f g => by rw [denote_seq, relation_seq])

/-- Identify programs with the same full finite outcomes in this model. -/
abbrev SemanticPrograms := CategoryTheory.Quotient (semantics rules spec).homRel

def project : Programs rules.quote D P ⥤ SemanticPrograms rules spec :=
  CategoryTheory.Quotient.functor (semantics rules spec).homRel

def quotientSemantics : SemanticPrograms rules spec ⥤ RelCat :=
  CategoryTheory.Quotient.lift _ (semantics rules spec) (fun _ _ _ _ h => h)

end Silmaril.Calculi.ForspCategory
