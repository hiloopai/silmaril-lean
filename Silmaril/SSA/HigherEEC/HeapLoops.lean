module

public import Silmaril.SSA.HigherEEC.ResourceThms
public import Silmaril.SSA.HeapLocal.Elgot.Thms

/-! # Running structural loops on an owned resource through HeapLocal iteration -/

@[expose] public section

namespace Silmaril.SSA.HigherEEC.Structural

open _root_.SSA (NomSepAlg)
open HeapSlice (Family Hom)
open HeapLocal

variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H]
  (X : Family A H) {Y Z : Family A H} {B C : Type} {b : Bool}

noncomputable section

/-- The resource state remains in the same family but may change its footprint. -/
abbrev Action (b : Bool) (B : Type) := Arr b X (bundle X B)

def put (b : Bool) (i : B) : Action X b B := ret b (slot X i)

/-- Supply the returned value to a continuation, threading the updated resource. -/
def feed (f : Action X b B) (g : B → Arr b X Y) : Arr b X Y :=
  kc f (assemble X g)

theorem put_feed (i : B) (g : B → Arr b X Y) : feed X (put X b i) g = g i :=
  ret_kc _ _

theorem assemble_kc (f : B → Arr b X Y) (g : Arr b Y Z) :
    kc (assemble X f) g = assemble X (fun i => kc (f i) g) := rfl

theorem feed_kc (f : Action X b B) (g : B → Arr b X Y) (k : Arr b Y Z) :
    kc (feed X f g) k = feed X f (fun i => kc (g i) k) :=
  kc_assoc _ _ _

theorem feed_feed (f : Action X b B) (g : B → Action X b C) (k : C → Arr b X Y) :
    feed X (feed X f g) k = feed X f (fun i => feed X (g i) k) :=
  feed_kc X _ _ _

/-- Move the exit or recursive tag outside the resource bundle. -/
def splitTag : C ⊕ B → K X (plus (bundle X C) (bundle X B))
  | .inl i => ret true ((slot X i).comp (injL _ _))
  | .inr i => ret true ((slot X i).comp (injR _ _))

def body (f : B → Action X true (C ⊕ B)) :
    K (bundle X B) (plus (bundle X C) (bundle X B)) :=
  assemble X fun i => feed X (f i) (splitTag X)

/-- Feedback uses the actual heap-local loop. The caller's structural
context can be held fixed while the recursive state and resource change. -/
def loop (f : B → Action X true (C ⊕ B)) (i : B) : Action X true C :=
  (slot X i).comp (iter (body X f))

theorem loop_hits (f : B → Action X true (C ⊕ B)) (i : B) (x : X)
    (r : _root_.SSA.Nom.Res A (bundle X C)) :
    Hits (loop X f i) x r ↔ ∃ n, Hits (approx (body X f) n) (slot X i x) r :=
  iter_hits (body X f) (slot X i x) r

end
end Silmaril.SSA.HigherEEC.Structural
