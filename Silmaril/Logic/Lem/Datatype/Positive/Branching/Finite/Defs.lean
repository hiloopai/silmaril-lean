module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Model
public import Silmaril.Logic.Lem.Datatype.Indexed.Induction

/-! # Comparing a regular W-type with the finite indexed representation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Finite
open Core
variable {H : Header} {heads : H.Index → TypeCtor}

/-- On the regular overlap, every recursive occurrence returns to the
chosen assignment of its member. No recursive carrier map is an input. -/
inductive Match (V : H.Atom → Type) (q : ∀ i, Indexed.Instance (heads i)) :
    {s : Field H} → Code s → (a : Indexed.Form H) → Indexed.Context heads a → Type 1
  | atom {d z : H.Atom} {v : HOL.Pointed} (e : V d ≃ v.carrier) : Match V q (.atom d) (.atom z) v
  | member (i : H.Index) : Match V q (.member i) (.member i) (q i)
  | prod {s t} {x : Code s} {y : Code t} {a b u v} (l : Match V q x a u) (r : Match V q y b v) :
      Match V q (.prod x y) (.prod a b) (u, v)
  | list {s} {x : Code s} {a u} (l : Match V q x a u) : Match V q (.list x) (.list a) u
  | power {s} {x : Code s} {a u d} {b : Indexed.Input} (e : b.Index ≃ V d) (l : Match V q x a u) :
      Match V q (.power d x) (.power b a) u

variable {G F : Group H} {L : Labels G} {K : Indexed.Labels F heads}
  {D : TypeModel} {V : H.Atom → Type} {q : ∀ i, Indexed.Instance (heads i)}

/-- The finite and W-type recipes can differ. Compare constructor tags,
ordered slots and the actual contexts computed by the finite labels. -/
structure Alignment (L : Labels G) (V : H.Atom → Type) (K : Indexed.Labels F heads) (D : TypeModel)
    (q : ∀ i, Indexed.Instance (heads i)) where
  tag (i : H.Index) : G.Tag i ≃ F.Tag i
  slot (i : H.Index) (c : G.Tag i) : G.Slot i c ≃ F.Slot i (tag i c)
  field (i : H.Index) (c : G.Tag i) (j : G.Slot i c) :
    Match V q (L.slot i c j) (K.form i (tag i c) (slot i c j))
      ((K.slot i (tag i c) (slot i c j)).context D (q i))

namespace Alignment
variable (E : Alignment L V K D q)

abbrev Arg (i : H.Index) (c : F.Tag i) (j : F.Slot i c) :=
  K.Value D (K.form i c j) ((K.slot i c j).context D (q i))

def node (i : H.Index) :
    (Σ c : G.Tag i, (j : G.Slot i c) → Arg (K := K) (D := D) (q := q) i (E.tag i c) (E.slot i c j)) ≃
      K.Value D (.member i) (q i) :=
  (Equiv.sigmaCongr (E.tag i) (fun c => Equiv.piCongrLeft (Arg i (E.tag i c)) (E.slot i c))).trans
    (K.nodeEquiv D i (q i)).symm

def encode : {s : Field H} → {x : Code s} → Tree L V x →
    {a : Indexed.Form H} → {u : Indexed.Context heads a} → Match V q x a u → K.Value D a u
  | _, _, .atom _ v, _, _, .atom e => (K.atomEquiv D _ _).symm (e v)
  | _, _, .node i c xs, _, _, .member _ => E.node i ⟨c, fun j => encode (xs j) (E.field i c j)⟩
  | _, _, .pair x y, _, _, .prod l r => (K.pairEquiv D _ _).symm (encode x l, encode y r)
  | _, _, .many n xs, _, _, .list l => (K.manyEquiv D _).symm ⟨n, fun j => encode (xs j) l⟩
  | _, _, .power _ xs, _, _, .power e l => (K.powerEquiv D _ _).symm (fun j => encode (xs (e j)) l)
termination_by structural _ _ t => t

end Alignment
end Silmaril.Logic.Lem.Datatype.Positive.Branching.Finite
