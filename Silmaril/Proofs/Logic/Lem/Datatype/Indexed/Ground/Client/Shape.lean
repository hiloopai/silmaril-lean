module

public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Fields

/-! # Substitution transports commute with the routed type constructors -/

public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Proofs
open Core
variable {D J : TypeModel}

private theorem list_cast {α β : Type} {a b : Ty 0} (s : Value D a = α) (t : Value J b = β) (e : β ≃ α) :
    (Types.cast a b s t e).list =
      Types.cast (.list a) (.list b) (congrArg List s) (congrArg List t) e.listEquivOfEquiv := by
  subst α; subst β; rfl

private theorem prod_cast {α β γ ξ : Type} {a b c d : Ty 0} (s : Value D a = α) (t : Value J b = β)
    (u : Value D c = γ) (v : Value J d = ξ) (e : β ≃ α) (f : ξ ≃ γ) :
    (Types.cast a b s t e).prod (Types.cast c d u v f) =
      Types.cast (.prod a c) (.prod b d) (congrArg₂ Prod s u) (congrArg₂ Prod t v) (e.prodCongr f) := by
  subst α; subst β; subst γ; subst ξ; rfl

private theorem child_cast {α β γ : Type} {a b c : Ty 0} (s : Value D a = α) (t : Value J b = β)
    (u : Value D c = γ) (e : β ≃ α) (v : α = γ) (eq : a = c) :
    Types.cast a b s t e = Types.cast c b u t (e.trans (Equiv.cast v)) := by
  subst c; subst γ; subst α; rfl

variable {H : Header} {G : Group H} {heads : H.Index → TypeCtor}
  {P : Plan heads} {L : Labels G heads} {F : Fields P L}
  (same : Agrees H.old J D) (h : L.Realizes D) (r : F.group.Realizes J)
  {p : TypeCtor} {x : Point p}

theorem shape_eq {s} {a : Label heads p s} {f : Field P.header} (m : Route P x a f) :
    shape same h r m = port same h r m := by
  induction m with
  | atom => rfl
  | child i ws ts k e =>
    have eq := congrArg (fun s : Site heads => s.2.type) e
    unfold shape object port routed
    apply child_cast
    simpa only [Labels.self, Point.type, Ty.specialize, Ty.subst, mappedArgs_eq, Point.next,
      Point.apply, Label.template, Numeric.Ty.erase] using eq
  | prod a b l r' => rw [shape, l, r']; apply prod_cast
  | list a ih => rw [shape, ih]; apply list_cast

end Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Proofs
