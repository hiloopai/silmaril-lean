module

public import Silmaril.Logic.Lem.Recursion.Spine.Search.Syntax
public import Silmaril.Logic.Lem.Pattern.Optional.Thms
public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Terms
public import Silmaril.Logic.Lem.Pattern.Linker.Defs

/-! # A closed structural search with an explicit exhaustion value -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Search
open Core Pattern

abbrev type (a k v : Ty 0) := Ty.arr (.list a) (.arr k v)
variable {F : Fragment} {a k v : Ty 0} {I : TypeModel} {O : @Observations I} {M : @Model I F}

/-- The key comparison is an open term elaborated under the lexical
policy. No interpretation of overloaded equality is presumed. -/
structure Searcher (M : Model F) (a k v : Ty 0) where
  data : Includes M Data.model
  lists : Includes M Lists.model
  prim : Includes M Primitives.model
  make : Closed F (.arr (.prod k v) a)
  view : View M (.ctor make)
  compare : Term F ((one k).push k) .bool

namespace Searcher
variable (u : Searcher (O := O) M a k v)

/-- A hit is a constructor image satisfying the actual comparison. -/
def Hit (δ : TyEnv 0) (x : Val δ a) (q : Val δ k) (y : Val δ v) : Prop :=
  ∃ z, x = u.make.value M δ (z, y) ∧ u.compare.eval M δ (((emptyEnv δ).push q).push z) = true

/-- The source has no successful derivation for an exhausted search. -/
inductive Finds (δ : TyEnv 0) (q : Val δ k) : List (Val δ a) → Val δ v → Prop where
  | found {x xs y} : u.Hit δ x q y → Finds δ q (x :: xs) y
  | next {x xs y} : (¬ ∃ z, u.Hit δ x q z) → Finds δ q xs y → Finds δ q (x :: xs) y

def accepts : Closed F (.arr a .bool) := .lam (u.view.test (.var 0))
def extract : Closed F (.arr a (.prod k v)) := .lam (u.view.select (.var 0))
def guardTerm : Closed F (.arr k (.arr k .bool)) := .lam (.lam u.compare)

/-- Partial observation of one action. The payload is demanded only
when the selected constructor test succeeds. -/
def candidate (δ : TyEnv 0) (q : Val δ k) (x : Val δ a) : Option (Val δ v) :=
  if (show Bool from u.accepts.value M δ x) then
    let pair := u.extract.value M δ x
    if (show Bool from u.guardTerm.value M δ q pair.1) then some pair.2 else none
  else none

def scan (δ : TyEnv 0) (xs : List (Val δ a)) (q : Val δ k) :=
  xs.findSome? (u.candidate δ q)

/-- Both source clauses, with no constraint on the empty input. -/
def Equations (δ : TyEnv 0) (f : Val δ (type a k v)) : Prop :=
  ∀ x xs q, (∀ y, u.Hit δ x q y → f (x :: xs) q = y) ∧
    ((¬ ∃ y, u.Hit δ x q y) → f (x :: xs) q = f xs q)

def seed : Closed F (.arr k v) :=
  .lam (Optional.defaultTerm u.data u.lists u.prim v)

/-- The tail result is a function of the query. Choose the function
before applying it so a successful row does not demand a later hit. -/
def step : Closed F (.arr a (.arr (.arr k v) (.arr k v))) :=
  let state := Ty.arr k v
  let Γ := (one a).push state
  let head : Term F Γ a := .var 1
  let payload : Term F (Γ.push k) (.prod k v) := .app (Ordered.weaken u.extract) (.var 2)
  let key := Term.app ((Data.fst k v).map u.data.hom) payload
  let test : Term F (Γ.push k) .bool := .app (.app (Ordered.weaken u.guardTerm) (.var 0)) key
  let hit : Term F (Γ.push k) state :=
    .lam (.app ((Data.snd k v).map u.data.hom) (.app (Ordered.weaken u.extract) (.var 3)))
  let choose : Term F Γ state :=
    .lam (.app (.app (.app (.app ((Data.cond state).map u.data.hom) test) hit) (.var 1)) (.var 0))
  .lam (.lam (.app (.app (.app ((Data.cond state).map u.data.hom) (.app (Ordered.weaken u.accepts) head)) choose) (.var 0)))

def body : Closed F (type a k v) :=
  .app (.app ((Lists.foldr a (.arr k v)).map u.lists.hom) u.step) u.seed

end Searcher
end Silmaril.Logic.Lem.Recursion.Spine.Search
