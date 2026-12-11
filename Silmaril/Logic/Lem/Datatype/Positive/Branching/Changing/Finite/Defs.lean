module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Model
public import Silmaril.Logic.Lem.Datatype.Indexed.Induction

/-! # Matching indexed interpretations at every child instance -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Finite
open Core
variable {H : Header} {heads : H.Index → TypeCtor}

/-- The corresponding assignment can vary at every recursive edge. -/
abbrev Instances (heads : H.Index → TypeCtor) := (i : H.Index) → At H → Indexed.Instance (heads i)

inductive Match (f : Instances heads) :
    {s : Field H} → Code s → Context s → (a : Indexed.Form H) → Indexed.Context heads a → Type 1
  | atom {d z : H.Atom} {u v : HOL.Pointed} (e : u.carrier ≃ v.carrier) : Match f (.atom d) u (.atom z) v
  | member (i : H.Index) (q : At H) : Match f (.member i) q (.member i) (f i q)
  | prod {s t} {x : Code s} {y : Code t} {u v a b k l} (p : Match f x u a k) (r : Match f y v b l) :
      Match f (.prod x y) (u,v) (.prod a b) (k,l)
  | list {s} {x : Code s} {u a k} (p : Match f x u a k) : Match f (.list x) u (.list a) k
  | power {s} {x : Code s} {d : H.Atom} {w : HOL.Pointed} {u a k} {b : Indexed.Input}
      (e : b.Index ≃ w.carrier) (p : Match f x u a k) : Match f (.power d x) (w,u) (.power b a) k

variable {G F : Group H} {L : Labels G indexed} {E : Contexts G} {K : Indexed.Labels F heads}
  {J : TypeModel} {f : Instances heads}

structure Alignment (L : Labels G indexed) (E : Contexts G) (K : Indexed.Labels F heads)
    (J : TypeModel) (f : Instances heads) where
  tag (i : H.Index) : G.Tag i ≃ F.Tag i
  slot (i : H.Index) (c : G.Tag i) : G.Slot i c ≃ F.Slot i (tag i c)
  arg (i : H.Index) (q : At H) (c : G.Tag i) (j : G.Slot i c) :
    Match f (L.slot i c j).1 (E i c j q) (K.form i (tag i c) (slot i c j))
      ((K.slot i (tag i c) (slot i c j)).context J (f i q))

namespace Alignment
variable (A : Alignment L E K J f)

abbrev Arg (i : H.Index) (q : At H) (c : F.Tag i) (j : F.Slot i c) :=
  K.Value J (K.form i c j) ((K.slot i c j).context J (f i q))

def reorder (i : H.Index) (q : At H) (c : G.Tag i) :=
  Equiv.piCongrLeft (Arg (K := K) (J := J) (f := f) i q (A.tag i c)) (A.slot i c)

def node (i : H.Index) (q : At H) :=
  (Equiv.sigmaCongr (A.tag i) (A.reorder i q)).trans (K.nodeEquiv J i (f i q)).symm

def encode : {s : Field H} → {x : Code s} → {u : Context s} → Tree L E x u →
    {a : Indexed.Form H} → {v : Indexed.Context heads a} → Match f x u a v → K.Value J a v
  | _, _, _, .atom _ v, _, _, .atom e => (K.atomEquiv J _ _).symm (e v)
  | .member i, .member _, q, .node _ c xs, _, _, .member .. => A.node i q ⟨c, fun j => encode (xs j) (A.arg i q c j)⟩
  | _, _, _, .pair x y, _, _, .prod l r => (K.pairEquiv J _ _).symm (encode x l, encode y r)
  | _, _, _, .many n xs, _, _, .list p => (K.manyEquiv J _).symm ⟨n, fun j => encode (xs j) p⟩
  | _, _, _, .power _ xs, _, _, .power e p => (K.powerEquiv J _ _).symm (fun j => encode (xs (e j)) p)
termination_by structural _ _ _ t => t

end Alignment
end Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Finite
