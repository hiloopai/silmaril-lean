module

public import Silmaril.Semantics.Resource.Defs

/-! # Contracts for typed functions, observable replies and outparameters -/

@[expose] public section

namespace Silmaril.Semantics.CallSpec

/-- A caller obligation and a relation on the original input and result. -/
structure Spec (A B : Type _) where
  pre : A → Prop
  post : A → B → Prop

/-- A symbol, syntax node or configuration can select a typed contract.
Registration makes no assertion about an implementation. -/
class HasSpec {K : Sort _} (key : K) (A B : outParam (Type _)) where
  spec : Spec A B

export HasSpec (spec)

variable {A B C E : Type _}

/-- Correctness of a total Lean function on the admitted inputs. -/
def Spec.Holds (s : Spec A B) (f : A → B) : Prop :=
  ∀ a, s.pre a → s.post a (f a)

def Spec.graph (f : A → B) : Spec A B :=
  ⟨fun _ => True, fun a b => b = f a⟩

/-- Every allowed intermediate result must be admitted by the continuation. -/
def Spec.seq (s : Spec A B) (t : Spec B C) : Spec A C where
  pre a := s.pre a ∧ ∀ b, s.post a b → t.pre b
  post a c := ∃ b, s.post a b ∧ t.post b c

/-- Attach an exact observation list, possibly empty, to a return. -/
def Spec.record (s : Spec A B) (events : A → B → List E) : Spec A (List E × B) where
  pre := s.pre
  post a r := s.post a r.2 ∧ r.1 = events a r.2

def record (events : A → B → List E) (f : A → B) (a : A) : List E × B :=
  let b := f a
  (events a b, b)

/-- Sequence observed calls. The second call receives the first value.
Any replies needed by the second call can be passed in that value. -/
def Spec.seqEvents (s : Spec A (List E × B)) (t : Spec B (List E × C)) :
    Spec A (List E × C) :=
  s.seq ⟨fun r => t.pre r.2, fun r z =>
    ∃ tail, t.post r.2 (tail, z.2) ∧ z.1 = r.1 ++ tail⟩

def seqEvents (f : A → List E × B) (g : B → List E × C) (a : A) : List E × C :=
  let r := f a
  let z := g r.2
  (r.1 ++ z.1, z.2)

/-- Logical cells with no partial overlap. Equal locations denote the same cell. -/
abbrev Store (L V : Type _) := L → V

variable {I L V R : Type _}

/-- Apply writes in list order, so later assignments replace earlier ones. -/
def commit [DecidableEq L] (m : Store L V) (ws : List (L × V)) : Store L V :=
  ws.foldl (fun old w k => if k = w.1 then w.2 else old k) m

/-- A calling layout reads a snapshot, then uses the logical reply to
determine the ordered writes and the value returned to the caller. -/
class OutParams {K : Sort _} (key : K) (I L V A B R : outParam (Type _)) where
  read : I → Store L V → A
  writes : I → B → List (L × V)
  result : B → R

variable {K : Sort _} (key : K) [layout : OutParams key I L V A B R] [DecidableEq L]

/-- Retain the logical reply for the resource library's frame and sequence rules. -/
def Spec.resource (s : Spec A B) : Resource.Contract (Store L V) I B L where
  step i m b n := s.pre (layout.read i m) ∧ s.post (layout.read i m) b ∧
    n = commit m (layout.writes i b)
  writes i b := (layout.writes i b).map Prod.fst

/-- Hide the logical reply behind an ordinary return and the final store. -/
def Spec.out (s : Spec A B) : Spec (I × Store L V) (R × Store L V) where
  pre x := s.pre (layout.read x.1 x.2)
  post x y := ∃ b, (s.resource key).step x.1 x.2 b y.2 ∧ y.1 = layout.result b

def runOut (f : A → B) (x : I × Store L V) : R × Store L V :=
  let b := f (layout.read x.1 x.2)
  (layout.result b, commit x.2 (layout.writes x.1 b))

end Silmaril.Semantics.CallSpec
