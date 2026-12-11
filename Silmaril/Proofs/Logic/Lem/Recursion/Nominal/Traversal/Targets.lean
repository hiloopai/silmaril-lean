module

public import Silmaril.Logic.Lem.Recursion.Nominal.Traversal.Terms

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Traversal.Exports.Proofs
open Core Indreln.Binders
variable {k : Elaboration.Key} {v : Elaboration.Frame} {a : Tree}
  (u : Exports v k a) (m : @Pattern.Includes v.types _ _ v.runtime u.h.model)

private theorem read {F : Fragment} {I : TypeModel} {M : Model F} {δ : TyEnv 0}
    {d : Nat} {Γ : Ctx 0 d} {t : Ty 0} (c : F.Const ⟨0, t⟩) (ρ : Env δ Γ) :
    (global c).eval M δ ρ = M _ c δ :=
  eq_of_heq ((Ref.mk _ c Ty.param).eval_term t.subst_id M δ ρ)

theorem targets (data : @Model.reduct v.types _ _ v.data v.runtime = @Data.model v.types) :
    letI := v.types; ClosedTargets (u.sides m.hom) v.runtime := by
  let _ := v.types
  refine (closedTargets_iff _ _).2 ?_
  intro j δ
  have l (y : Val δ a.result) : v.runtime _ (leaf m.hom) δ y = a.ofLeaf u.h δ y := by
    let z := Datatype.Group.Sym.op (G := a.group) Fin.elim0 Tree.root Tree.tip .ctor
    exact (congrFun (congrFun (congrFun (congrFun m.agrees _) z) δ) y).trans
      (u.h.ctor_eq (ν := Fin.elim0) (δ := δ) (i := Tree.root) (c := Tree.tip) (fun _ => y))
  have n (ys : List (Val δ a.edge)) : v.runtime _ (node m.hom) δ ys = a.ofNode u.h δ ys := by
    let z := Datatype.Group.Sym.op (G := a.group) Fin.elim0 Tree.root Tree.fork .ctor
    exact (congrFun (congrFun (congrFun (congrFun m.agrees _) z) δ) ys).trans
      (u.h.ctor_eq (ν := Fin.elim0) (δ := δ) (i := Tree.root) (c := Tree.fork) (fun _ => ys))
  have all {d : Nat} {Γ : Ctx 0 d} (ρ : Env δ Γ) :
      (u.allRef.term (a := All.ty a.edge) rfl).eval v.runtime δ ρ =
        v.runtime _ u.all (fun _ => a.edge.denote δ) :=
    eq_of_heq (u.allRef.eval_term (a := All.ty a.edge) rfl v.runtime δ ρ)
  cases j
  · simp only [sides, Term.value, Term.eval, read]
    funext y x
    change v.runtime _ u.fn δ (v.runtime _ (leaf m.hom) δ y) x = y x
    rw [l y]
    exact (u.equations δ).1 y x
  · simp only [sides, Term.value, Term.eval, read, all, Term.eval_map, data, Data.eval_snd]
    funext ys x
    change v.runtime _ u.fn δ (v.runtime _ (node m.hom) δ ys) x =
      v.runtime _ u.all (fun _ => a.edge.denote δ) (fun y => v.runtime _ u.fn δ y.2 x) ys
    rw [n ys]
    exact (u.equations δ).2 ys x

end Silmaril.Logic.Lem.Recursion.Nominal.Traversal.Exports.Proofs
