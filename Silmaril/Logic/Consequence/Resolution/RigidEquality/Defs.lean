module

public import Silmaril.Logic.Consequence.Resolution.Defs
public import Silmaril.Logic.Smt.Euf.Defs

/-! Clause replay with equality over declared constants of uninterpreted sorts. -/

@[expose] public section

namespace Silmaril.Consequence.Resolution.RigidEquality

open Silmaril.Logic.Smt

/-- Constant names and their uninterpreted sorts. -/
abbrev Declarations := List (String × String)

/-- The only uninterpreted operations are the declared constants. -/
inductive Symbol (decls : Declarations) :
    (n : Nat) → (Fin n → Uflia.SortCode String) → Uflia.SortCode String → Type where
  | rigid (name : String) {sort : String} (declared : decls.lookup name = some sort) :
      Symbol decls 0 Fin.elim0 (.user sort)

def signature (decls : Declarations) : Uflia.Signature String := ⟨Symbol decls⟩

abbrev Model (decls : Declarations) := Uflia.Model (signature decls)

/-- An SMT equality atom whose operands have the same declared sort. -/
def atom {decls : Declarations} {x y sort : String}
    (hx : decls.lookup x = some sort) (hy : decls.lookup y = some sort) : Euf.Atom (signature decls) :=
  ⟨.user sort, .app (Symbol.rigid x hx) (fun i => i.elim0),
    .app (Symbol.rigid y hy) (fun i => i.elim0)⟩

def eq (x y : String) : SE := .list [.atom "=", .atom x, .atom y]

/-- Interpret binary equality via the existing typed SMT model. -/
noncomputable def valuation {decls : Declarations} (model : Model decls) : SE → Prop
  | .list [.atom "=", .atom x, .atom y] =>
    ∃ (sort : String) (hx : decls.lookup x = some sort) (hy : decls.lookup y = some sort),
      model.Holds (atom hx hy).toSmt
  | _ => False

/-- Satisfaction of an assertion, with the usual propositional connectives. -/
noncomputable def Holds {decls : Declarations} (model : Model decls) : SE → Prop :=
  Resolution.Holds (valuation model)

def compatible (decls : Declarations) (x y : String) : Bool :=
  match decls.lookup x with
  | some sort => decls.lookup y == some sort
  | none => false

mutual

/-- Recognize the assertion fragment before replay. -/
def isFormula (decls : Declarations) : SE → Bool
  | .atom "true" | .atom "false" => true
  | .list [.atom "=", .atom x, .atom y] => compatible decls x y
  | .list [.atom "not", a] => isFormula decls a
  | .list (.atom "and" :: as) | .list (.atom "or" :: as) => allFormulas decls as
  | _ => false

def allFormulas (decls : Declarations) : List SE → Bool
  | [] => true
  | a :: as => isFormula decls a && allFormulas decls as

end

inductive Rule where
  | propositional (rule : Resolution.Rule)
  | notSymm
  | trans

/-- One unit disequality premise, with precisely its reversal as the conclusion. -/
def checkNotSymm (decls : Declarations) (premises : List Clause) (conclusion : Clause) : Bool :=
  match premises with
  | [[.list [.atom "not", .list [.atom "=", .atom x, .atom y]]]] =>
    compatible decls x y && decide (conclusion = [neg (eq y x)])
  | _ => false

/-- Two directed unit equalities `x = y` and `y = z` give exactly the unit `x = z`.
All three constants must be declared in the same uninterpreted sort. -/
def checkTrans (decls : Declarations) (premises : List Clause) (conclusion : Clause) : Bool :=
  match premises with
  | [[.list [.atom "=", .atom x, .atom y]], [.list [.atom "=", .atom y', .atom z]]] =>
    match decls.lookup y with
    | some sort =>
      decide (y' = y ∧ decls.lookup x = some sort ∧ decls.lookup z = some sort ∧
        conclusion = [eq x z])
    | none => false
  | _ => false

def system (decls : Declarations) : DerivationSystem Clause where
  Rule := Rule
  Instance r ps c := match r with
    | .propositional p => Resolution.system.Instance p ps c
    | .notSymm => checkNotSymm decls ps c = true
    | .trans => checkTrans decls ps c = true

instance (decls : Declarations) : ∀ r ps c, Decidable ((system decls).Instance r ps c)
  | .propositional r, ps, c =>
    (inferInstance : ∀ p ps c, Decidable (Resolution.system.Instance p ps c)) r ps c
  | .notSymm, ps, c => inferInstanceAs (Decidable (checkNotSymm decls ps c = true))
  | .trans, ps, c => inferInstanceAs (Decidable (checkTrans decls ps c = true))

/-- Check proof lines against these assertions and require a final empty clause. -/
def finish (decls : Declarations) (assertions : List SE) (lines : List (Line Rule Clause)) : Bool :=
  decide ((decls.map Prod.fst).Nodup) && allFormulas decls assertions &&
    (system decls).checkLines (assertions.map ([·])) [] lines &&
    decide ((lines.getLast?.map Line.concl) = some [])

end Silmaril.Consequence.Resolution.RigidEquality
