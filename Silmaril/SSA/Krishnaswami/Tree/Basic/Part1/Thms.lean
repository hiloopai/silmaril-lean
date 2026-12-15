module

public import Silmaril.SSA.Krishnaswami.Tree.Basic.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Tree.Basic.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Tree/Basic.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open OmegaCompletePartialOrder

variable {Act : Type u} (R : Act → Type u) {X Y Z : Type u}

namespace Raw

variable {R}

/-- Below anything but a node of the right action there is nothing. -/
theorem Wf.root_of_dom {t : Raw R X} (h : Wf t) (s : Σ a, R a) (p : Path R)
    (hd : (t (s :: p)).Dom) : Sum.inr s.1 ∈ t [] :=
  Wf.proof_root_of_dom h s p hd

theorem Wf.eq_none_of_root_none {t : Raw R X} (h : Wf t) (s : Σ a, R a) (p : Path R)
    (h0 : t [] = Part.none) : t (s :: p) = Part.none :=
  Wf.proof_eq_none_of_root_none h s p h0

theorem Wf.eq_none_of_root_ret {t : Raw R X} (h : Wf t) (s : Σ a, R a) (p : Path R) {x : X}
    (h0 : t [] = Part.some (Sum.inl x)) : t (s :: p) = Part.none :=
  Wf.proof_eq_none_of_root_ret h s p h0

theorem ret_wf (x : X) : Wf (ret x : Raw R X) := by
  intro p s hd
  cases p <;> exact hd.elim

theorem bind_ret_left (x : X) (k : X → Raw R Y) (p : Path R) : bind k p (ret x) = k x p := by
  cases p <;> simp [bind, ret]

theorem bind_none (k : X → Raw R Y) (p : Path R) : bind k p (fun _ => Part.none) = Part.none := by
  cases p <;> simp [bind]

theorem bind_ret_right {t : Raw R X} (h : Wf t) (p : Path R) : bind ret p t = t p :=
  proof_bind_ret_right h p

theorem bind_assoc (k : X → Raw R Y) (l : Y → Raw R Z) (p : Path R) (t : Raw R X) :
    bind l p (fun q => bind k q t) = bind (fun x q => bind l q (k x)) p t :=
  proof_bind_assoc k l p t

theorem bind_wf {t : Raw R X} (h : Wf t) {k : X → Raw R Y} (hk : ∀ x, Wf (k x)) :
    Wf (fun p => bind k p t) :=
  proof_bind_wf h hk

/-- Sequencing is ω-continuous in the tree and the continuation together. -/
theorem bind_cont (p : Path R) :
    ωScottContinuous fun kt : (X → Raw R Y) × Raw R X => bind kt.1 p kt.2 :=
  proof_bind_cont p

/-- Well-formedness is closed under least upper bounds of chains. -/
theorem wf_ωSup (c : Chain (Raw R X)) (h : ∀ t ∈ c, Wf t) : Wf (ωSup c) :=
  proof_wf_ωSup c h

open Classical in
/-- The tree with the action `a` at the root and the subtree `κ r` at the result `r`. -/
noncomputable def node (a : Act) (κ : R a → Raw R X) : Raw R X
  | [] => Part.some (Sum.inr a)
  | s :: p => if h : s.1 = a then κ (h ▸ s.2) p else Part.none

end Raw

end SSA
