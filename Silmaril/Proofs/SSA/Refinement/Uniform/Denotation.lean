module

public import Silmaril.SSA.Refinement.Uniform.Labels.Defs

/-!
# Denotations of the two actual closed terms

Extends Silmaril’s `LocalPoolUniformity.Labels` to designated syntax with a silent loop.

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.Uniform

open Nom Pool SepAlg
open PoolTraces.Uniformity (Rank Ledger Credit permits extendsMap)
open scoped Pointwise ProdAlg PoolTraces.Uniformity

namespace Labels

open _root_.SSA.Ref _root_.SSA.Designated.SC _root_.SSA.Designated.Ref

namespace Proofs

variable {X : Type}

private theorem opBind (a : sig.Act) (f : sig.R a → Code X) :
    Tree.bind (Tree.thrF (Tree.op (R := sig.R) a)) f = Tree.node ⟨.inl a.kind, a.arg⟩ f := by
  unfold Tree.op
  rw [Tree.thrF_node, Tree.bind_node]
  congr 1
  funext k
  erw [Tree.thrF_ret, Tree.ret_bind]

private theorem childDen {Γ} {ξ : Comp Γ} (γ : model.toInterpretation.env Γ) :
    Tree.bind ((child (ξ := ξ)).den γ) (fun _ => (Tree.stopT : Code X)) = ⊥ := by
  let spin : Unit → Code (Unit ⊕ Unit) := fun x => Tree.ret (.inr x)
  have hb : Tree.dagger spin () = ⊥ := by
    by_contra hn
    obtain ⟨x, _, h, _⟩ := Tree.dagger_ne_bot hn
    exact h x rfl
  change Tree.bind (Tree.bind (Tree.dagger spin ()) Tree.ret) _ = _
  rw [hb, Tree.bot_bind, Tree.bot_bind]

theorem sourceDen (γ : model.toInterpretation.env []) : source.den γ = linked := by
  funext l
  simp only [source, Designated.Ref.CTm.den]
  erw [opBind]
  unfold linked issue
  congr 1
  · erw [Interpretation.val.eq_8, Interpretation.val.eq_1, Interpretation.var.eq_1]
  funext k
  erw [Tree.thrOp_bind]
  unfold park
  congr 1
  funext b
  cases b with
  | inl _ =>
    dsimp only [Sum.elim_inl]
    erw [Interpretation.val.eq_1, Interpretation.var.eq_2, Interpretation.var.eq_1]
  | inr _ => exact childDen _

theorem targetDen (γ : model.toInterpretation.env []) : target.den γ = ranked := by
  funext x
  simp only [target, Designated.Ref.CTm.den]
  erw [opBind]
  unfold ranked issue
  congr 1
  · erw [Interpretation.val.eq_7, Interpretation.val.eq_4]
  funext k
  erw [Tree.thrOp_bind]
  unfold park
  congr 1
  funext b
  cases b with
  | inl _ => rfl
  | inr _ => exact childDen _

theorem roundLDen (γ : model.toInterpretation.env []) (x : ℤ) : roundL.den γ x = projected x := by
  unfold roundL
  erw [Designated.Ref.CTm.den_ssubst_lab, sourceDen]
  unfold projected
  congr 1
  funext y
  cases y with
  | inl _ => rfl
  | inr z =>
    change (erase.ssubst (.snd .stoup)).den γ z = _
    erw [Designated.Ref.CTm.den_ssubst_lab, Tree.ret_bind]
    rfl

theorem roundRDen (γ : model.toInterpretation.env []) (x : ℤ) : roundR.den γ x = ranked () := by
  unfold roundR
  erw [Designated.Ref.CTm.den_ssubst_lab, Tree.ret_bind, targetDen]

theorem feedbackLDen (γ : model.toInterpretation.env []) (x : ℤ) : feedbackL.den γ x = Tree.dagger linked x := by
  change Tree.bind (Tree.dagger (source.den γ) x) Tree.ret = _
  erw [sourceDen, Tree.bind_ret]

theorem feedbackRDen (γ : model.toInterpretation.env []) (x : ℤ) : feedbackR.den γ x = Tree.dagger ranked () := by
  unfold feedbackR
  erw [Designated.Ref.CTm.den_ssubst_lab, Tree.ret_bind]
  change Tree.bind (Tree.dagger (target.den γ) ()) Tree.ret = _
  erw [targetDen, Tree.bind_ret]

end Proofs

end Labels

end SSA.Refinement.Uniform
