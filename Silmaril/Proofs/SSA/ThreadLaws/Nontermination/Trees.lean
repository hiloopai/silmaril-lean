module

public import Silmaril.SSA.ThreadLaws.Nontermination.Defs
public import Silmaril.SSA.Krishnaswami.Std.HeapAlong.Thms

/-! Reducing both orders to trees in Neel Krishnaswami's standard model.
The least-fixed-point calculation follows the sequential example
`Silmaril.SSA.AssertionCompleteness.spin_den`. -/

public section

namespace Silmaril.Proofs.SSA.ThreadLaws.Nontermination

open _root_.SSA Nom Ref SepAlg Std
open Silmaril.SSA.ThreadLaws.Commute Silmaril.SSA.ThreadLaws.Nontermination
open scoped ProdAlg

noncomputable section

theorem spin_den (γ : (model ℤ).env Γ) : spin.den γ = ⊥ := by
  let c : Unit → T.Tr (Unit ⊕ Unit) := fun u => Tree.ret (.inr u)
  change Tree.bind (Tree.dagger c ()) Tree.ret = ⊥
  rw [Tree.bind_ret]
  apply bot_unique
  exact Tree.dagger_le c (φ := fun _ => ⊥) (fun _ => by simp [Tree.dagF, c, Tree.ret_bind]) _

abbrev freed : T.Tr Unit :=
  _root_.SSA.Tree.node (⟨.inl (.inl SEOp.free), (1 : ℤ)⟩ : (thrSigF ℤ T.Fml (model ℤ).sig).Act) (fun _ => ⊥)

private theorem free_bind :
    Tree.bind (free.den arg) (fun _ => (⊥ : T.Tr Unit)) = freed := by
  change Tree.bind (Tree.bind (Tree.thrF (𝔸 := ℤ) (Fml := T.Fml)
    ((model ℤ).act SEOp.free ((model ℤ).val (.var .z) arg))) (fun _ => Tree.ret ()))
    (fun _ => (⊥ : T.Tr Unit)) = _
  erw [Std.val_var_z, act_free]
  erw [Tree.op, Tree.thrF_node, Tree.bind_node, Tree.bind_node]
  apply congrArg (_root_.SSA.Tree.node _)
  funext u
  erw [Tree.thrF_ret, Tree.ret_bind, Tree.ret_bind]

private theorem left_den (c d : CTm T Γ (.arr .unit) .reg) :
    (left c d done).den arg = Tree.bind (c.den arg) (fun _ => d.den arg) := by
  change Tree.bind _ (fun x => (CTm.slet (.lam done) d).wk.den (arg, x)) = _
  apply congrArg (Tree.bind (c.den arg))
  funext x
  erw [CTm.den_wk (A := .unit) (CTm.slet (.lam done) d) arg x]
  exact Tree.bind_ret (d.den arg)

private theorem right_den (c d : CTm T Γ (.arr .unit) .reg) :
    (right c d done).den arg = Tree.bind (d.den arg) (fun _ => c.den arg) := by
  change Tree.bind _ (fun x => Tree.bind (c.wk.den (arg, x))
    (fun u => done.wk.den ((arg, x), u))) = _
  apply congrArg (Tree.bind (d.den arg))
  funext x
  erw [CTm.den_wk (A := .unit) c arg x]
  exact Tree.bind_ret (c.den arg)

theorem spin_left : (left spin free done).den arg = ⊥ := by
  rw [left_den, spin_den, Tree.bot_bind]

theorem spin_right : (right free spin done).den arg = ⊥ := by
  rw [right_den, spin_den, Tree.bot_bind]

theorem free_left : (left free spin done).den arg = freed := by
  rw [left_den, spin_den, free_bind]

theorem free_right : (right spin free done).den arg = freed := by
  rw [right_den, spin_den, free_bind]

end

end Silmaril.Proofs.SSA.ThreadLaws.Nontermination
