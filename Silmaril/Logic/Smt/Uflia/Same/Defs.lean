module

public import Silmaril.Logic.Smt.Uflia.Defs

/-! # Structural comparison of ground UFLIA terms

`Term.same sym p q` compares two ground terms node by node. Built-in operations are compared
by constructor and parameters; uninterpreted symbols are compared by a caller-supplied
`SymbolTest`, whose acceptance must certify equal arities, sorts and symbols. Acceptance
of the whole comparison therefore certifies equal sorts and equal terms (`Term.same_sound`).
A false result proves nothing: a symbol test may decline to match equal symbols.

Every definition is structurally recursive, with no hashing, so the kernel can evaluate it,
for instance under `decide +kernel`. The cost is linear in the smaller term per comparison.
-/

@[expose] public section

namespace Silmaril.Logic.Smt.Uflia

variable {U : Type} {A : Signature U}

/-- A comparison of uninterpreted symbols. Acceptance certifies the same arity, input sorts,
output sort and symbol. -/
structure SymbolTest (A : Signature U) where
  compare : ∀ {n inputs output n' inputs' output'},
    A.operations n inputs output → A.operations n' inputs' output' → Bool
  sound : ∀ {n inputs output n' inputs' output'}
    {f : A.operations n inputs output} {g : A.operations n' inputs' output'},
    compare f g = true → n = n' ∧ inputs ≍ inputs' ∧ output = output' ∧ f ≍ g

/-- `f 0 && … && f (n - 1)`, by structural recursion on `n`. -/
def allFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f 0 && allFin n (fun k => f k.succ)

variable [DecidableEq U]

/-- Compare built-in operations by constructor and parameter; UF symbols by `sym`. -/
def Operation.same (sym : SymbolTest A) {n inputs output n' inputs' output'} :
    Operation A n inputs output → Operation A n' inputs' output' → Bool
  | .uf f, .uf g => sym.compare f g
  | .boolean a, .boolean b => a == b
  | .integer a, .integer b => a == b
  | .add, .add => true
  | .sub, .sub => true
  | .scale a, .scale b => a == b
  | .le, .le => true
  | .lt, .lt => true
  | .eq s, .eq t => s == t
  | .not, .not => true
  | .and, .and => true
  | .or, .or => true
  | .ite s, .ite t => s == t
  | _, _ => false

/-- Compare two ground terms node by node, at possibly different sorts. -/
def Term.same (sym : SymbolTest A) {s : SortCode U} (p : Term A s) {t : SortCode U}
    (q : Term A t) : Bool :=
  match p, q with
  | .var i, _ => i.elim0
  | .app _ _, .var j => j.elim0
  | .app (n := n) op args, .app (n := n') op' args' =>
    Operation.same sym (show Operation A _ _ _ from op) (show Operation A _ _ _ from op') &&
      if h : n = n' then allFin n fun k => Term.same sym (args k) (args' (k.cast h)) else false
termination_by structural p

end Silmaril.Logic.Smt.Uflia
