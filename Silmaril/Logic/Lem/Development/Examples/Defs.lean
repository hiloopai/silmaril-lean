module

public import Silmaril.Logic.Lem.Development.Source.Thms
public import Silmaril.Logic.Lem.Development.Primitives.Thms

/-! # An open Boolean interface and a checked definition over it -/

@[expose] public section

namespace Silmaril.Logic.Lem.Development.Examples.Open

open Core
open Elaboration (World Primitives single Single)

abbrev unary : Scheme := ⟨0, .arr .bool .bool⟩

def table {I : TypeModel} (b : Bool) : Model (single unary)
  | _, .fresh, _ => fun y => b || y

abbrev base := World.start {target := .hol} TypeModel.unit

/-- The designated implementation is always true. The semantic
contract below also permits the identity implementation. -/
def input : Primitives base where
  frag := single unary
  names k := if k = ["A", "input"] then some ⟨_, .fresh⟩ else none
  fresh _ _ _ := rfl
  unique k l _ h k' := by simp at h k'; exact h.1.trans k'.1.symm
  reference := table true
  implementation := table true
  correct := rfl
  abstractModel := fun [_] => table true

abbrev imports := base.install input

def allowed : PrimitiveRelation base.frag input.frag :=
  fun M v => ∃ b, v = @table M.types b

def imported : Contract imports.frag :=
  (fixed base).extend Hom.left (primitives allowed)

def call {d : Nat} {Γ : Ctx 0 d} : Term imports.frag Γ unary.body :=
  Indreln.Binders.global (F := imports.frag) (Sum.inr (@Single.fresh unary))

def body : Elaboration.Body imports.frag unary := .lam (.app call (.var 0))

def addition := Elaboration.Extension.add imports ["B", "f"] unary body rfl

def env : Signature := ⟨_, follow pinned addition imported⟩

def model (b : Bool) : Interpretation env.frag :=
  Directives.Inline.extend (Elaboration.define body) (join (runtime base) (table b))

/-- A closed premise at one input and a conclusion open in one Boolean variable. -/
def premise : Sentence env.frag :=
  ((Term.app (Γ := Fin.elim0) call (.bool false)).map Hom.left).close

def conclusion : Sentence env.frag :=
  (Term.app (Γ := (fun _ : Fin 1 => .bool : Ctx 0 1))
    (Indreln.Binders.global (F := env.frag) (Sum.inr (@Single.fresh unary))) (.var 0)).close

/-- The designated implementation supports this inline expansion. -/
def alternate : Elaboration.SavedBody imports.runtime imports.lookup ["A", "input"] where
  scheme := unary
  sym := .inr .fresh
  found := rfl
  term := .lam (.bool true)
  agrees _ := rfl

def alternateLaw := Lem.ToHOL.equation (Indreln.Binders.global alternate.sym) alternate.term

/-- A fresh internal primitive with no public spelling. -/
def auxiliary : Primitives env.world where
  frag := single unary
  names _ := none
  fresh _ _ h := by cases h
  unique _ _ _ h := by cases h
  reference := table false
  implementation := table false
  correct := rfl
  abstractModel := fun [_] => table false

end Silmaril.Logic.Lem.Development.Examples.Open
