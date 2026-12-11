module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Finite.Defs

public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Finite.Proofs
open Core
variable {H : Header} {heads : H.Index → TypeCtor}
  {G F : Group H} {L : Labels G} {K : Indexed.Labels F heads}
  {D : TypeModel} {V : H.Atom → Type} {q : ∀ i, Indexed.Instance (heads i)}
  (E : Alignment L V K D q)

private theorem inj {s : Field H} {x : Code s} (t : Tree L V x) :
    ∀ {a u} (m : Match V q x a u) (v : Tree L V x), E.encode t m = E.encode v m → t = v := by
  induction t with
  | atom d z =>
    rintro _ _ ⟨e⟩ ⟨_, w⟩ eq
    exact congrArg (Tree.atom d) (e.injective ((K.atomEquiv D _ _).symm.injective eq))
  | node i c xs ih =>
    intro a u m v eq
    cases m; cases v with
    | node _ k ys =>
      obtain ⟨rfl, es⟩ := Sigma.mk.inj ((E.node i).injective eq)
      exact congrArg (Tree.node i c) (funext fun j => ih j _ _ (congrFun (eq_of_heq es) j))
  | pair x y l r =>
    intro a u m v eq
    cases m; cases v
    obtain ⟨ex, ey⟩ := Prod.mk.inj ((K.pairEquiv D _ _).symm.injective eq)
    exact congrArg₂ Tree.pair (l _ _ ex) (r _ _ ey)
  | many n xs ih =>
    intro a u m v eq
    cases m; cases v
    obtain ⟨rfl, es⟩ := Sigma.mk.inj ((K.manyEquiv D _).symm.injective eq)
    exact congrArg (Tree.many n) (funext fun j => ih j _ _ (congrFun (eq_of_heq es) j))
  | power d xs ih =>
    intro a u m v eq
    cases m with
    | power e l =>
      cases v
      have es := (K.powerEquiv D _ _).symm.injective eq
      refine congrArg (Tree.power d) (funext fun j => ?_)
      obtain ⟨k, rfl⟩ := e.surjective j
      exact ih _ l _ (congrFun es k)

private def covers (a : Indexed.Form H) (u : Indexed.Context heads a) (y : K.Value D a u) : Prop :=
  ∀ {s : Field H} {x : Code s} (m : Match V q x a u), ∃ t, E.encode t m = y

private theorem surj {a : Indexed.Form H} {u : Indexed.Context heads a} (y : K.Value D a u) :
    covers E a u y := by
  have alg : K.Algebra D (covers E) := {
    atom _ _ w := by
      rintro _ _ ⟨e⟩
      obtain ⟨v, rfl⟩ := e.surjective w
      exact ⟨.atom _ v, rfl⟩
    pair _ _ l r := by
      intro s x hh; cases hh; rename_i m n
      obtain ⟨v, ev⟩ := l m
      obtain ⟨w, ew⟩ := r n
      exact ⟨.pair v w, congrArg _ (congrArg₂ Prod.mk ev ew)⟩
    many _ n ys ih := by
      intro s x hh; cases hh; rename_i m
      choose ts es using fun j => ih j m
      exact ⟨.many n ts, congrArg _ (congrArg (Sigma.mk n) (funext es))⟩
    power d _ _ ys ih := by
      intro s x hh; cases hh; rename_i e m
      choose ts es using fun j => ih j m
      refine ⟨.power _ (fun j => ts (e.symm j)), congrArg _ (funext fun j => ?_)⟩
      exact (congrArg (fun k => E.encode (ts k) m) (e.symm_apply_apply j)).trans (es j)
    wrapped _ _ _ _ _ _ := by intro s x m; cases m
    node i _ k ys ih := by
      intro s x m
      cases m
      obtain ⟨c, rfl⟩ := (E.tag i).surjective k
      choose ts es using fun j => ih (E.slot i c j) (E.field i c j)
      refine ⟨.node i c ts, ?_⟩
      let e := Equiv.piCongrLeft (Alignment.Arg (K := K) (D := D) (q := q) i (E.tag i c)) (E.slot i c)
      have eq : e (fun j => E.encode (ts j) (E.field i c j)) = ys := e.eq_symm_apply.mp (funext es)
      exact congrArg (K.nodeEquiv D i (q i)).symm (congrArg (Sigma.mk (E.tag i c)) eq) }
  intro s x m; exact alg.fold y m

theorem bijective {s : Field H} {x : Code s} {a : Indexed.Form H} {u : Indexed.Context heads a}
    (m : Match V q x a u) : Function.Bijective (fun t => E.encode t m) :=
  ⟨fun t v => inj E t m v, fun y => surj E y m⟩
end Silmaril.Logic.Lem.Datatype.Positive.Branching.Finite.Proofs
