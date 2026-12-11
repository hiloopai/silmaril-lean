module

public import Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Example

/-! # Guarded matching across two unary alternatives of an allocated datatype -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Uniform
open Core Datatype Datatype.Indexed Example.Vine
variable {D : TypeModel} {H : Header} {G : Group H}
  (h : Adapter.Interpretation G D) (i : H.Index) (q : Instance (h.head i))

/-- A single field may contain a pair, list or another instantiated member. -/
structure Unary (A : Type) where
  tag : G.Tag i
  arity : (G.layout i tag).arity = 1
  payload : Val q.2 (h.fields i q.1 tag (z arity)) = A

variable {h i q} {A B X : Type} (a : Unary h i q A)

def Unary.make (v : A) : Carrier D (h.head i) q :=
  h.make i q.1 q.2 a.tag (one a.arity _ (cast a.payload.symm v))

def Unary.get (x : Carrier D (h.head i) q) : A :=
  cast a.payload (h.select i q.1 q.2 a.tag x (z a.arity))

def Unary.hit := h.test i q.1 q.2 a.tag

/-- Right is the branch being matched. The total selector is unconstrained on left values. -/
structure Layer (X A B : Type) where
  pack : A ⊕ B ≃ X
  hit : X → Bool
  get : X → B
  match_iff : ∀ x b, x = pack (.inr b) ↔ hit x = true ∧ get x = b

namespace Layer

variable (l : Layer X A B) {Y C E : Type} (r : Layer Y C E) (a : A ≃ C) (b : B ≃ E)

def map : X ≃ Y := l.pack.symm.trans ((a.sumCongr b).trans r.pack)

variable {V K R : Type} (v : Layer V A (A × K)) (k : Layer K (List R) (Bool × A))

def grow (flag x : A) : V :=
  v.pack (.inr (flag, k.pack (.inr (true, x))))

def guard (t : V) : Bool :=
  if v.hit t then (if k.hit (v.get t).2 then true else false) else false

def fetch (d : A) (t : V) : A :=
  if guard v k t then (k.get (v.get t).2).2 else d

end Layer
end Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Uniform
