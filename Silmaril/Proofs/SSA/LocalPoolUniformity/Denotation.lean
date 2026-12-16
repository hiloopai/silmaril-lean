module

public import Silmaril.SSA.LocalPoolUniformity.Labels.Defs

/-! Denotations of actual label terms, including substitution under binders
and the stop continuation installed by a typed fork. -/

public section

namespace SSA.LocalPoolUniformity.Labels.Proofs

open Nom SepAlg Ref
open scoped ProdAlg Pool.PoolTraces.Uniformity

variable {X : Type}

private theorem opBind (a : sig.Act) (f : sig.R a → Code X) :
    Tree.bind (Tree.thrF (Tree.op (R := sig.R) a)) f = Tree.node ⟨.inl a.kind, a.arg⟩ f := by
  unfold Tree.op
  rw [Tree.thrF_node, Tree.bind_node]
  congr 1
  funext k
  erw [Tree.thrF_ret, Tree.ret_bind]

private theorem childDen {Γ} (γ : model.env Γ) :
    Tree.bind (child.den γ) (fun _ => (Tree.stopT : Code X)) = waiting := by
  simp only [child, CTm.den, Ref.Model.act, actT, Ref.Model.val, Ref.Model.var]
  erw [opBind, Tree.bind_node]
  unfold waiting
  congr 1
  exact funext fun e : PEmpty => e.elim

theorem sourceDen (γ : model.env []) : source.den γ = linked := by
  funext l
  simp only [source, CTm.den, Ref.Model.act, actT, Ref.Model.val, Ref.Model.var]
  erw [opBind]
  unfold linked issue
  congr 1
  · erw [Model.val.eq_8, Model.val.eq_1, Model.var.eq_1]
  funext k
  erw [Tree.thrOp_bind]
  unfold park
  congr 1
  funext b
  cases b with
  | inl _ => rfl
  | inr _ => exact childDen _

theorem targetDen (γ : model.env []) : target.den γ = ranked := by
  funext x
  simp only [target, CTm.den, Ref.Model.act, actT, Ref.Model.val]
  erw [opBind]
  unfold ranked issue
  congr 1
  · erw [Model.val.eq_7, Model.val.eq_4]
  funext k
  erw [Tree.thrOp_bind]
  unfold park
  congr 1
  funext b
  cases b with
  | inl _ => rfl
  | inr _ => exact childDen _

theorem roundLDen (γ : model.env []) (x : ℤ) : roundL.den γ x = projected x := by
  unfold roundL
  erw [CTm.den_ssubst_lab, sourceDen]
  unfold projected
  congr 1
  funext y
  cases y with
  | inl _ => rfl
  | inr z =>
    change (erase.ssubst (.snd .stoup)).den γ z = _
    erw [CTm.den_ssubst_lab, Tree.ret_bind]
    rfl

theorem roundRDen (γ : model.env []) (x : ℤ) : roundR.den γ x = ranked () := by
  unfold roundR
  erw [CTm.den_ssubst_lab, Tree.ret_bind, targetDen]

theorem feedbackLDen (γ : model.env []) (x : ℤ) : feedbackL.den γ x = Tree.dagger linked x := by
  change Tree.bind (Tree.dagger (source.den γ) x) Tree.ret = _
  erw [sourceDen, Tree.bind_ret]

theorem feedbackRDen (γ : model.env []) (x : ℤ) : feedbackR.den γ x = Tree.dagger ranked () := by
  unfold feedbackR
  erw [CTm.den_ssubst_lab, Tree.ret_bind]
  change Tree.bind (Tree.dagger (target.den γ) ()) Tree.ret = _
  erw [targetDen, Tree.bind_ret]

end SSA.LocalPoolUniformity.Labels.Proofs
