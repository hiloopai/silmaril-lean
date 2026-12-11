module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Guarded.Defs

public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.Guarded.Proofs
open Core Indreln.Binders

variable {F : Fragment} {I : TypeModel} {n d m : Nat} {Γ : Ctx n d} {t : Ty n}

private theorem select (D : Hom Data.fragment F) (M : Model F) (hd : M.reduct D = Data.model)
    (p : Args m t) (u : Term F Γ p.test) (x y : Term F Γ t) (δ : TyEnv n) (ρ : Env δ Γ) :
    (p.select D u x y).eval M δ ρ = p.choose (u.eval M δ ρ) (x.eval M δ ρ) (y.eval M δ ρ) := by
  induction p generalizing d with
  | done r => simp only [Args.select, Term.eval, Term.eval_map, hd]; rfl
  | next a p ih =>
    funext z
    simp only [Args.select, Term.eval, ih, eval_rename]
    erw [eval_rename]
    rfl

theorem valid_iff {v s src ps} {a t : Ty ps.length} (r : Rows v s src ps a t)
    (N : Model (v.frag.sum (decl t))) (hd : N.reduct (v.data.comp Hom.left) = Data.model) :
    r.arms.Valid N ↔ r.Equations N := by
  cases r with
  | mk c z e eq o p test yes =>
    unfold Arms.Valid Rows.Equations
    apply forall_congr'; intro δ
    apply forall_congr'; intro xs
    cases xs <;>
      simp only [Rows.arms, Arms.value, Term.value, select _ _ hd, weaken_eval, Term.eval_map]

end Silmaril.Logic.Lem.Recursion.Spine.Ordered.Guarded.Proofs
