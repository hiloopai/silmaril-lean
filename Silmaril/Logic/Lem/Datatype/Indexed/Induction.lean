module

public import Silmaril.Logic.Lem.Datatype.Indexed.Thms

/-! # Simultaneous induction and folds at changing parameter assignments -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Labels
open Core
universe u
variable {H : Header} {G : Group H} {heads : H.Index → TypeCtor}
  (L : Labels G heads) (D : TypeModel)

abbrev Motive := (s : Form H) → (q : Context heads s) → L.Value D s q → Sort u

/-- A proposition gives structural induction. A type computes a result.
The node case receives a hypothesis for each child at its own assignment.
Pair and list cases visit nested recursive fields. -/
structure Algebra (P : L.Motive D) where
  atom (a : H.Atom) (v : HOL.Pointed) (x : v.carrier) :
    P (.atom a) v ((L.atomEquiv D a v).symm x)
  node (i : H.Index) (q : Instance (heads i)) (c : G.Tag i)
    (xs : (j : G.Slot i c) → L.Value D (L.form i c j) ((L.slot i c j).context D q))
    (ih : ∀ j, P _ _ (xs j)) : P (.member i) q ((L.nodeEquiv D i q).symm ⟨c, xs⟩)
  pair {a b} {u : Context heads a} {v : Context heads b} (x : L.Value D a u) (y : L.Value D b v)
    (left : P _ _ x) (right : P _ _ y) : P (.prod a b) (u, v) ((L.pairEquiv D u v).symm (x, y))
  many {a} (q : Context heads a) (n : Nat) (xs : Fin n → L.Value D a q)
    (ih : ∀ j, P _ _ (xs j)) : P (.list a) q ((L.manyEquiv D q).symm ⟨n, xs⟩)
  power (d : Input) {a} (q : Context heads a) (xs : d.Index → L.Value D a q)
    (ih : ∀ j, P _ _ (xs j)) : P (.power d a) q ((L.powerEquiv D d q).symm xs)
  wrapped (w : Positive.Wrapper) {a} (q : Context heads a) (t : w.Shape) (xs : (w.paths t).Index → L.Value D a q)
    (ih : ∀ j, P _ _ (xs j)) : P (.wrap w a) q ((L.wrapEquiv D w q).symm ⟨t, xs⟩)

variable {L D} {P : L.Motive D} (b : L.Algebra D P)

def Algebra.visit : {s : Form H} → (t : L.Seed s) → (q : Context heads s) →
    (v : (L.payload D t q).carrier) → P s q ⟨t, v⟩
  | _, .atom a, q, x => b.atom a q x
  | _, .node i c xs, q, vs => b.node i q c (fun j => ⟨xs j, vs j⟩) (fun j => visit (xs j) _ (vs j))
  | _, .pair x y, q, vs => b.pair ⟨x, vs.1⟩ ⟨y, vs.2⟩ (visit x q.1 vs.1) (visit y q.2 vs.2)
  | .list a, .many n xs, q, vs => b.many (a := a) q n (fun j => ⟨xs j, vs j⟩) (fun j => visit (xs j) q (vs j))
  | .power d a, .power _ xs, q, vs =>
    b.power d (a := a) q (fun j => ⟨xs j, vs j⟩) (fun j => visit (xs j) q (vs j))
  | .wrap w a, .wrapped _ t xs, q, vs =>
    b.wrapped w (a := a) q t (fun j => ⟨xs j, vs j⟩) (fun j => visit (xs j) q (vs j))

def Algebra.fold {s : Form H} {q : Context heads s} (v : L.Value D s q) : P s q v :=
  b.visit v.1 q v.2

variable (i : H.Index) (q : Instance (heads i)) (c : G.Tag i)

theorem Algebra.fold_node
    (xs : (j : G.Slot i c) → L.Value D (L.form i c j) ((L.slot i c j).context D q)) :
    b.fold ((L.nodeEquiv D i q).symm ⟨c, xs⟩) = b.node i q c xs (fun j => b.fold (xs j)) := rfl

/-- Transport the recursion equation to the Core constructor. -/
theorem Realizes.fold_make (h : L.Realizes D) (xs : Curried.Args q.2 (L.args i q.1 c)) :
    let ys := fun j => (h.fieldEquiv q (L.slot i c j) (h.ready i c j)).symm (xs j)
    HEq (b.fold (cast (h.carrier i q.1 q.2) (h.make i q c xs)))
      (b.node i q c ys (fun j => b.fold (ys j))) := by
  change HEq (b.fold (cast _ (cast _ ((L.nodeEquiv D i q).symm _)))) _
  rw [cast_cast, cast_eq]; rfl

end Silmaril.Logic.Lem.Datatype.Indexed.Labels
