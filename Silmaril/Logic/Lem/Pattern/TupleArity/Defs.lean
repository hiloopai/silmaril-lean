module

public import Silmaril.Logic.Lem.Elaboration.Scope.Defs

/-! # Tuple arities visible in patterns on one input -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.TupleArity

/-- Positions in the source input type, before lowering to binary products.
Every element of a sequence has the same type. Constructor arguments and
record fields are compared only at the same source spelling. -/
inductive Part where
  | component (index : Nat)
  | element
  | argument (ctor : Elaboration.Key) (index : Nat)
  | field (name : Elaboration.Key)
  deriving DecidableEq

abbrev Groups := List (List Part × Nat)

def under (p : Part) (gs : Groups) : Groups :=
  gs.map fun (pos, n) => (p :: pos, n)

def indexed (part : Nat → Part) (gs : List Groups) : Groups :=
  gs.zipIdx.flatMap fun (g, i) => under (part i) g

/-- Type variables, aliases and unknown types contribute no arity. -/
def ofType : Surface.Ty → Groups
  | ⟨_, .paren t⟩ => ofType t
  | ⟨_, .tuple ts⟩ => ([], ts.length) :: indexed .component (ts.map ofType)
  | ⟨_, .app id [t]⟩ => if Elaboration.components id == ["list"] then under .element (ofType t) else []
  | _ => []
termination_by t => sizeOf t

/-- A binder can hold a whole tuple. An annotation and its subpattern
both constrain the same position. The tail of a cons keeps the input type. -/
def ofPattern : Surface.Pattern → Groups
  | ⟨_, .paren p⟩ | ⟨_, .alias p _⟩ => ofPattern p
  | ⟨_, .typed p ty⟩ => ofType ty ++ ofPattern p
  | ⟨_, .tuple ps⟩ => ([], ps.length) :: indexed .component (ps.map ofPattern)
  | ⟨_, .list ps⟩ | ⟨_, .vector ps⟩ => under .element (ps.flatMap ofPattern)
  | ⟨_, .cons h t⟩ => under .element (ofPattern h) ++ ofPattern t
  | ⟨_, .vectorConcat ps⟩ => ps.flatMap ofPattern
  | ⟨_, .app id ps⟩ => indexed (.argument (Elaboration.components id)) (ps.map ofPattern)
  | ⟨_, .record fs⟩ => fs.flatMap fun f => under (.field (Elaboration.components f.1)) (ofPattern f.2)
  | ⟨_, .wild⟩ | ⟨_, .lit _⟩ | ⟨_, .add ..⟩ => []
termination_by p => sizeOf p
decreasing_by
  all_goals first
    | decreasing_tactic
    | have := List.sizeOf_lt_of_mem ‹f ∈ fs›; cases f; simp_all; omega

/-- Every explicit group at a given position must have the same length. -/
def Consistent (gs : Groups) : Prop :=
  ∀ pos m n, (pos, m) ∈ gs → (pos, n) ∈ gs → m = n

/-- Compare each length with the first group at its position. -/
def consistent (gs : Groups) : Bool :=
  gs.all fun (pos, n) => gs.lookup pos == some n

end Silmaril.Logic.Lem.Pattern.TupleArity
