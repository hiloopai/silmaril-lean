module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Small
public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Model

/-! # Unfolding into the original arrow and child instance -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing
open Core
variable {H : Header} {G : Group H} {L : Labels G indexed} {E : Contexts G}
  {s t : Field H} {a : Code s} {b : Code t} {u : Context s} {v : Context t}

namespace Tree

def atomEquiv (d : H.Atom) (w : HOL.Pointed) : Tree L E (.atom d) w ≃ w.carrier where
  toFun | .atom _ x => x
  invFun := .atom d
  left_inv := by intro x; cases x; rfl
  right_inv _ := rfl

def pairEquiv : Tree L E (.prod a b) (u, v) ≃ Tree L E a u × Tree L E b v where
  toFun | .pair x y => (x, y)
  invFun p := .pair p.1 p.2
  left_inv := by intro x; cases x; rfl
  right_inv _ := rfl

def manyEquiv : Tree L E (.list a) u ≃ Σ n, Fin n → Tree L E a u where
  toFun | .many n xs => ⟨n, xs⟩
  invFun p := .many p.1 p.2
  left_inv := by intro x; cases x; rfl
  right_inv _ := rfl

def powerEquiv (d : H.Atom) (w : HOL.Pointed) : Tree L E (.power d a) (w, u) ≃ (w.carrier → Tree L E a u) where
  toFun | .power _ xs => xs
  invFun := .power d
  left_inv := by intro x; cases x; rfl
  right_inv _ := rfl

def nodeEquiv (i : H.Index) (q : At H) :
    Tree L E (.member i) q ≃ Σ c : G.Tag i, (j : G.Slot i c) → Tree L E (L.slot i c j).1 (E i c j q) where
  toFun | .node _ c xs => ⟨c, xs⟩
  invFun p := .node i p.1 p.2
  left_inv := by intro x; cases x; rfl
  right_inv _ := rfl

end Tree

variable {D : TypeModel} (h : L.Realizes D) (q : At H)

noncomputable def member (i : H.Index) : Tree L (contexts L D) (.member i) q ≃ Val q.2 (H.self q.1 i) :=
  Tree.equiv.trans (Equiv.cast (h q.1 q.2 i).symm)

noncomputable def field : {s : Field H} → (a : Code s) → (e : Route s) →
    Tree L (contexts L D) a (context D q s e) ≃ Val q.2 (type q.1 a e)
  | _, .atom d, _ => Tree.atomEquiv d _
  | _, .member i, .child _ ws ts => member h (Edge.next D q (.child i ws ts)) i
  | _, .prod a b, e => Tree.pairEquiv.trans ((field a e.1).prodCongr (field b e.2))
  | _, .list a, e => (Tree.manyEquiv.trans List.equivSigmaTuple.symm).trans (field a e).listEquivOfEquiv
  | _, .power d a, e => (Tree.powerEquiv d _).trans (Equiv.piCongrRight fun _ => field a e.2)

theorem apply_field (d : H.Atom) (e : Route s)
    (xs : Val q.2 (d.val.erase q.1) → Tree L (contexts L D) a (context D q s e)) (x : Val q.2 (d.val.erase q.1)) :
    field h q (.power d a) ((), e) (.power d xs) x = field h q a e (xs x) := rfl

noncomputable instance : Labels.View indexed where
  unfold {_ _ L _} h ν δ i :=
    (((member h (ν, δ) i).symm).trans (Tree.nodeEquiv i (ν, δ))).trans
      (Equiv.sigmaCongrRight fun c => Equiv.piCongrRight fun j => field h (ν, δ) (L.slot i c j).1 (L.slot i c j).2)

theorem tree_make (i : H.Index) (c : G.Tag i) (xs : Curried.Args q.2 (L.args q.1 i c)) :
    (member h q i).symm (h.make q.1 q.2 i c xs) =
      .node i c (fun j => (field h q (L.slot i c j).1 (L.slot i c j).2).symm (xs j)) :=
  (member h q i).symm_apply_apply _

end Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing
