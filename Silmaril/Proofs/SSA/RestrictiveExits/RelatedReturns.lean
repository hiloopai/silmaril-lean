module

public import Silmaril.Proofs.SSA.RestrictiveExits.RelatedSteps
public import Silmaril.Proofs.SSA.RestrictiveExits.Returns

/-! Track a safe concrete continuation which must restore its initial heap
at every return. The abstract resource retains the initial tokens and lockset. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Proofs.Allocation

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
  {Γ : Ctx sig} {A : sig.Ty} {l : sig.LTy}

variable {X : Type} [Nominal 𝔸 X] {start g : Owned (thr 𝔸)} {w : World 𝔸}

def Tracks (start : Owned (thr 𝔸)) (w : World 𝔸) (c : (thr 𝔸).Tr X) (g : Owned (thr 𝔸)) :=
  g.1.2 = start.1.2 ∧ g.2 = start.2 ∧ ∃ h D, w.Cells h g.1.1 ∧
    (model 𝔸).Mt.SafeD (thr 𝔸).sem (fun _ => Set.univ) (fun _ => ∅) D c (h,start.1.2) ∧
    (model 𝔸).Mt.EndsIn (fun _ => {y | y.2 = start.1.1}) D c h

theorem Tracks.ret {x : X} (init : w.Cells start.1.1 start.1.1)
    (run : Tracks start w (Tree.ret x) g) : g = start := by
  obtain ⟨tok,obs,h,_,cells,_,he⟩ := run
  have e : h = start.1.1 := he.ret
  subst h
  exact Prod.ext (Prod.ext (cells.unique init) tok) obs

theorem Tracks.step {f : SEOp} {a b : (model 𝔸).ty (sig.esrc f)}
    {k : (model 𝔸).ty (sig.etrg f) → (thr 𝔸).Tr X}
    (run : Tracks start w (Tree.bind (Tree.thrF ((model 𝔸).act f a)) k) g)
    (arg : w.ty (sig.esrc f) a b) {z y} {q q' d g' : Owned (thr 𝔸)}
    (pre : q ∈ liftS (((specs 𝔸).sp f).pre b z))
    (post : q' ∈ liftS (((specs 𝔸).sp f).post b z y)) (j : Join q d g) (j' : Join q' d g') :
    ∃ u x, w ≤ u ∧ u.ty (sig.etrg f) x y ∧ Tracks start u (k x) g' := by
  obtain ⟨tok,obs,h,D,cells,hs,he⟩ := run
  erw [Model.act, actT, Tree.op, Tree.thrF_node_mk, Tree.bind_node] at hs he
  obtain ⟨safe,advance⟩ := hs.unfold.base _ _ _ rfl _ _ (join_emp h)
  unfold Model.Mt Machine.withGhostT at safe
  rw [Machine.only_step_of trivial] at safe
  obtain ⟨u,B,x,h',m,act,fresh,rel,cells'⟩ :=
    match_step f D cells arg safe pre.1 post.1 j.1.1 j'.1.1
  have step : (model 𝔸).Mt.ActStep ⟨.inl f,a⟩ h B x h' := by
    unfold Machine.ActStep Model.Mt Machine.withGhostT
    rw [Machine.only_step_of trivial]
    exact act
  obtain ⟨v,jv,hs'⟩ := advance B x h' step fresh
  have eq : h' = v := join_func jv (join_emp _)
  subst v
  have he' := he.step (join_emp _) step fresh (join_emp _)
  erw [Tree.thrF_ret, Tree.ret_bind] at hs' he'
  have t : g.1.2 = g'.1.2 := join_func j.1.2 ((post.2.1.trans pre.2.1.symm) ▸ j'.1.2)
  have o : g.2 = g'.2 := join_func j.2 ((post.2.2.trans pre.2.2.symm) ▸ j'.2)
  exact ⟨u,x,m,rel,t.symm.trans tok,o.symm.trans obs,h',_,cells',hs',he'⟩

end Silmaril.SSA.RestrictiveExits.Proofs.Allocation
