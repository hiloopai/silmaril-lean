module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Defs

public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Proofs
open Core
variable {H : Header} {G : Group H} {P : Profiles} {L : Labels G (described P)} {E : Contexts G P}

theorem ext {s : Field H} {a : Code s} {u : ContextAt P s} (x y : Tree L E a u)
    (eq : ∀ k, x.cut k = y.cut k) : x = y := by
  induction x with
  | atom => cases y; exact congrArg (Tree.atom _) (eq 1)
  | node i c xs ih =>
    cases y with
    | node _ c' ys =>
      have tag : c = c' := congrArg Sigma.fst (eq 1)
      subst c'
      apply congrArg (Tree.node i c)
      exact funext fun j => ih j (ys j) fun k => congrFun (eq_of_heq (Sigma.mk.inj (eq (k+1))).2) j
  | pair x z ih jh =>
    cases y with
    | pair r t =>
      exact congrArg₂ Tree.pair (ih r fun k => congrArg Prod.fst (eq (k+1)))
        (jh t fun k => congrArg Prod.snd (eq (k+1)))
  | many n xs ih =>
    cases y with
    | many m ys =>
      have len : n = m := congrArg Sigma.fst (eq 1)
      subst m
      apply congrArg (Tree.many n)
      exact funext fun j => ih j (ys j) fun k => congrFun (eq_of_heq (Sigma.mk.inj (eq (k+1))).2) j
  | power d xs ih =>
    cases y with
    | power _ ys =>
      exact congrArg (Tree.power d) (funext fun j => ih j (ys j) fun k => congrFun (eq (k+1)) j)

theorem context_eq {I J : TypeModel} (same : Agrees H.old I J) {o : P.Owner} (q : At (P.localHeader H o)) (s : Field H) (e : RouteAt P o s) :
    context I q s e = context J q s e := by
  induction s with
  | atom d => exact (external d e).val.denote_eq same q.1 q.2 (external d e).property
  | member i =>
    cases e with
    | child _ ws ts =>
      exact congrArg (Prod.mk (fun j => (ws j).eval q.1))
        (funext fun j => (ts j).val.denote_eq same q.1 q.2 (ts j).property)
  | prod _ _ l r => exact congrArg₂ Prod.mk (l e.1) (r e.2)
  | list _ ix => exact ix e

end Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Proofs
