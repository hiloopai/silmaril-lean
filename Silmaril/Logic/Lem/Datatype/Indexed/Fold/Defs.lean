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
def Results.at (R : Results heads) : (s : Form H) → Context heads s → Type
  | .atom _, q => q.carrier
  | .member i, q => R i q
  | .prod a b, q => R.at a q.1 × R.at b q.2
  | .list a, q => List (R.at a q)
  | .power d a, q => d.Index → R.at a q
  | .wrap w a, q => w.Applied (R.at a q)

/-- Sum counts from recursive positions only. An external payload may
itself be a datatype or a function. It contributes zero. -/
def Results.total : (s : Form H) → (q : Context heads s) →
    Results.at (fun _ _ => Nat) s q → Nat
  | .atom _, _, _ => 0
  | .member _, _, n => n
  | .prod a b, q, xy => total a q.1 xy.1 + total b q.2 xy.2
  | .list a, q, xs => (List.map (total a q) xs).sum
  | .power d a, q, f => (d.enum.map fun j => total a q (f j)).sum
  | .wrap w a, q, x => ((w.paths x.1).enum.map fun j => total a q (x.2 j)).sum

namespace Label
variable {p : TypeCtor} (q : Instance p)

/-- An induction hypothesis at each recursive position of the actual field. -/
def All (P : (i : H.Index) → (r : Instance (heads i)) → Carrier D (heads i) r → Prop) :
    {s : Field H} → (a : Label heads p s) → a.Ready D → Val q.2 (a.template.erase q.1) → Prop
  | _, .atom _, _, _ => True
  | _, .child i ws ts, _, x => P i ((child i ws ts).context D q) x
  | _, .prod a b, r, xy => All P a r.1 xy.1 ∧ All P b r.2 xy.2
  | _, .list a, r, xs => ∀ x ∈ (show List _ from xs), All P a r x
  | _, .power _ a, r, x => ∀ j, All P a r (x j)
  | _, .wrap w _ ws a, r, x =>
    let t := unpack q w ws a r.1 x
    ∀ j, All P a r.2 (t.2 j)

def mapChildren {R : Results heads}
    (f : (i : H.Index) → (r : Instance (heads i)) → Carrier D (heads i) r → R i r) :
    {s : Field H} → (a : Label heads p s) → a.Ready D → Val q.2 (a.template.erase q.1) → R.at a.form (a.context D q)
  | _, .atom _, _, x => x
  | _, .child i ws ts, _, x => f i ((child i ws ts).context D q) x
  | _, .prod a b, r, xy => (mapChildren f a r.1 xy.1, mapChildren f b r.2 xy.2)
  | _, .list a, r, xs => List.map (mapChildren f a r) xs
  | _, .power d a, r, x => fun j => mapChildren f a r (x (d.equiv D q.1 q.2 j))
  | _, .wrap w _ ws a, r, x => (unpack q w ws a r.1 x).map (mapChildren f a r.2)

end Label

namespace Labels
variable {G : Group H} (L : Labels G heads)

/-- One branch per constructor. A recursive result can depend on the
type arguments and numeric widths chosen on that edge. -/
abbrev Branches (D : TypeModel) (R : Results heads) :=
  (i : H.Index) → (q : Instance (heads i)) → (c : G.Tag i) →
    ((j : G.Slot i c) → R.at (L.form i c j) ((L.slot i c j).context D q)) → R i q

variable {L} {R : Results heads}

def Branches.algebra (b : L.Branches D R) : L.Algebra D (fun s q _ => R.at s q) where
  atom _ _ x := x
  node i q c _ ys := b i q c ys
  pair _ _ x y := (x, y)
  many _ _ _ ys := List.ofFn ys
  power _ _ _ _ ys := ys
  wrapped _ _ _ t _ ys := ⟨t, ys⟩

/-- The existing structural traversal implements this fold for all assignments. -/
def Realizes.fold (h : L.Realizes D) (b : L.Branches D R)
    (i : H.Index) (q : Instance (heads i)) (x : Carrier D (heads i) q) : R i q :=
  b.algebra.fold (cast (h.carrier i q.1 q.2) x)

def countNodes (L : Labels G heads) (D : TypeModel) : L.Branches D (fun _ _ => Nat) :=
  fun i q c ns => (List.ofFn fun j => Results.total (L.form i c j) ((L.slot i c j).context D q) (ns j)).sum + 1

/-- Number of constructor occurrences from this mutual group. -/
def Realizes.nodeCount (h : L.Realizes D) (i : H.Index) (q : Instance (heads i))
    (x : Carrier D (heads i) q) : Nat := h.fold (L.countNodes D) i q x

end Labels
end Silmaril.Logic.Lem.Datatype.Indexed
