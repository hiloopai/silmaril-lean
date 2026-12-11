module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Thms

/-! # Recovering the installed operators in the semantic world -/

public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Proofs
open Elaboration Core CrossTarget Observations
variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)
variable {m : Nat} {Γ : Ctx 0 m} {a b c : Ty 0}

open Datatype.Adapter (anchor Schema scheme)

theorem imported_value (o : Numbers.Op (Numbers.Rational.types d.prepared.types))
    (ok : d.prepared.numbers.lookup o.key = some o)
    (u : Export (world d) o.key o.scheme) (used : Numbers.Agreement.provided d o.key)
    (x : val d o.ty) (h : HEq (o.run Fin.elim0) x) : eval d (mono u) = x := by
  obtain ⟨hd, c, e, f⟩ := Numbers.Agreement.installed d used ok
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (e.symm.trans u.property))).2
  let _ := D d
  have m := Ref.eval_term (Γ := Fin.elim0) (Ref.mk o.scheme u.val Ty.param)
    o.ty.subst_id (M d) Fin.elim0 (fun i => i.elim0)
  have eq := (tr (carriers d) u.val Fin.elim0).symm.trans (tr hd u.val Fin.elim0)
  exact eq_of_heq (m.trans (eq.trans ((heq_of_eq (f Fin.elim0)).trans h)))

theorem equality (e : Exports (world d)) (k : Ty 0) [DecidableEq (val d k)] :
    HEq (M d Basic.Op.structural.scheme e.eq.val (fun _ => @Ty.denote _ (D d) Fin.elim0 k))
      (fun (x y : val d k) => decide (x = y)) := by
  let _ := D d
  let δ : TyEnv 1 := fun _ => Ty.denote Fin.elim0 k
  have eq : (world d).runtime Basic.Op.structural.scheme e.eq.val δ =
      (fun (x y : val d k) => decide (x = y)) := by
    symm
    funext x y
    exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans
      (ToIsabelle.Basic.atSymbol e.eq.property.1 e.eq.property.2 δ x y).symm)
  exact (tr (carriers d) e.eq.val _).symm.trans (heq_of_eq eq)

theorem transportOp {w : World} {B} (e : w.types = B) {g : Schema} {u}
    (y : w.frag.Const u) (l : g.group.Realizes B) (x : g.group.Sym u)
    (ok : w.runtime u y = (e.symm ▸ l : g.group.Realizes w.types).model u x) :
    HEq (w.runtimeAt e u y) (l.model u x) := by cases e; exact heq_of_eq ok

end Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Proofs
