module

public import Silmaril.Logic.Lem.Datatype.Indexed.Induction

/-! # Structural folds on instantiated nominal carriers -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Indexed
open Core

variable {H : Header} {heads : H.Index → TypeCtor} {D : TypeModel}

abbrev Carrier (D : TypeModel) (p : TypeCtor) (q : Instance p) :=
  @Val _ D q.2 (Labels.self p q.1)

abbrev Results (heads : H.Index → TypeCtor) := (i : H.Index) → Instance (heads i) → Type

/-- Keep external data unchanged and replace each recursive child with
the result at the child's member and assignment. -/
def Results.at (R : Results heads) : (s : Field H) → Context heads s → Type
  | .atom _, q => q.carrier
  | .member i, q => R i q
  | .prod a b, q => R.at a q.1 × R.at b q.2
  | .list a, q => List (R.at a q)

namespace Label
variable {p : TypeCtor} (q : Instance p)

/-- An induction hypothesis at each recursive position of the actual field. -/
def All (P : (i : H.Index) → (r : Instance (heads i)) → Carrier D (heads i) r → Prop) :
    {s : Field H} → (a : Label heads p s) → Val q.2 (a.template.erase q.1) → Prop
  | _, .atom _, _ => True
  | _, .child i ws ts, x => P i ((child i ws ts).context D q) x
  | _, .prod a b, xy => All P a xy.1 ∧ All P b xy.2
  | _, .list a, xs => ∀ x ∈ (show List _ from xs), All P a x

def mapChildren {R : Results heads}
    (f : (i : H.Index) → (r : Instance (heads i)) → Carrier D (heads i) r → R i r) :
    {s : Field H} → (a : Label heads p s) → Val q.2 (a.template.erase q.1) → R.at s (a.context D q)
  | _, .atom _, x => x
  | _, .child i ws ts, x => f i ((child i ws ts).context D q) x
  | _, .prod a b, xy => (mapChildren f a xy.1, mapChildren f b xy.2)
  | _, .list a, xs => List.map (mapChildren f a) xs

end Label

namespace Labels
variable {G : Group H} (L : Labels G heads)

/-- One branch per constructor. A recursive result can depend on the
type arguments and numeric widths chosen on that edge. -/
abbrev Branches (D : TypeModel) (R : Results heads) :=
  (i : H.Index) → (q : Instance (heads i)) → (c : G.Tag i) →
    ((j : G.Slot i c) → R.at (G.field i c j) ((L.slot i c j).context D q)) → R i q

variable {L} {R : Results heads}

def Branches.algebra (b : L.Branches D R) : L.Algebra D (fun s q _ => R.at s q) where
  atom _ _ x := x
  node i q c _ ys := b i q c ys
  pair _ _ x y := (x, y)
  many _ _ _ ys := List.ofFn ys

/-- The existing structural traversal implements this fold for all assignments. -/
def Realizes.fold (h : L.Realizes D) (b : L.Branches D R)
    (i : H.Index) (q : Instance (heads i)) (x : Carrier D (heads i) q) : R i q :=
  b.algebra.fold (cast (h i q.1 q.2) x)

end Labels
end Silmaril.Logic.Lem.Datatype.Indexed
