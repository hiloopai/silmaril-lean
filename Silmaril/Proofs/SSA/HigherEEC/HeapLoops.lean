module

public import Silmaril.SSA.HigherEEC.HeapLoops

public section

namespace Silmaril.Proofs.SSA.HigherEEC.HeapLoops

open _root_.SSA (NomSepAlg)
open Silmaril.SSA.HeapSlice (Family Hom)
open Silmaril.SSA.HeapLocal Silmaril.SSA.HigherEEC.Structural

variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H]
  (X : Family A H) {Y Z : Family A H} {B C D : Type}

noncomputable section

-- One calculation with the two branch injections suffices for all four laws.
private theorem split_kc (e : K (bundle X C) Y) (r : K (bundle X B) Y) (j : C ⊕ B) :
    kc (splitTag X j) (copair e r) =
      Sum.elim (fun k => (slot X k).comp e) (fun k => (slot X k).comp r) j := by
  cases j <;> exact ret_kc _ _

private theorem body_kc (f : B → Action X true (C ⊕ B))
    (e : K (bundle X C) Y) (r : K (bundle X B) Y) :
    kc (body X f) (copair e r) =
      assemble X fun i => feed X (f i)
        (Sum.elim (fun k => (slot X k).comp e) (fun k => (slot X k).comp r)) := by
  rw [body, assemble_kc]
  simp only [feed_kc, split_kc]

theorem loop_fix (f : B → Action X true (C ⊕ B)) (i : B) :
    loop X f i = feed X (f i) (Sum.elim (put X true) (loop X f)) := by
  have h := iter_fix (body X f)
  rw [step, body_kc] at h
  exact congrArg (slot X i).comp h

theorem loop_bind (f : B → Action X true (C ⊕ B)) (g : C → Action X true D) (i : B) :
    feed X (loop X f i) g = loop X (fun j => feed X (f j)
      (Sum.elim (fun k => feed X (g k) (fun l => put X true (.inl l))) (fun l => put X true (.inr l)))) i := by
  unfold loop
  rw [feed, pre_kc, iter_natural]
  apply congrArg (fun h => (slot X i).comp (iter h))
  rw [changeExit, body_kc, body]
  apply congrArg (assemble X)
  funext j
  rw [feed_feed]
  apply congrArg (feed X (f j))
  funext k
  cases k with
  | inl c =>
    simp only [Sum.elim_inl, feed_feed, put_feed]
    rfl
  | inr b =>
    simp only [Sum.elim_inr, put_feed]
    rfl

private theorem change_fold {U : Family A H} (f : K Y (plus U Y)) (g : K U (plus Z Y)) :
    kc (changeExit f g) (ret true (foldLoop Z Y)) = kc f (copair g (ret true (injR Z Y))) := by
  rw [changeExit, kc_assoc, copair_kc, kc_assoc, ret_kc, ret_kc]
  change kc f (copair (kc g (unit true _)) _) = _
  rw [kc_unit]
  rfl

theorem loop_diag (f : B → Action X true ((C ⊕ B) ⊕ B)) (i : B) :
    loop X (loop X f) i = loop X (fun j => feed X (f j)
      (fun k => put X true (Sum.elim id Sum.inr k))) i := by
  have h : body X (loop X f) = iter (changeExit (body X f) (assemble X (splitTag X))) :=
    iter_natural _ _
  rw [loop, h, iter_codiagonal, change_fold]
  unfold loop
  apply congrArg (fun t => (slot X i).comp (iter t))
  rw [body_kc, body]
  apply congrArg (assemble X)
  funext j
  rw [feed_feed]
  apply congrArg (feed X (f j))
  funext k
  rw [put_feed]
  cases k <;> rfl

theorem loop_uniform (f : B → Action X true (C ⊕ B)) (g : D → Action X true (C ⊕ D))
    (u : B → D) (h : ∀ i, feed X (f i) (fun j => put X true (j.map id u)) = g (u i)) (i : B) :
    loop X f i = loop X g (u i) := by
  let v := assemble X (fun j => slot X (u j))
  have sq : kc (body X f) (ret true (changeLoop (bundle X C) v)) = v.comp (body X g) := by
    rw [changeLoop, ret, copair_comp, body_kc]
    apply bundle_ext X
    intro j
    change feed X (f j) _ = feed X (g (u j)) (splitTag X)
    rw [← h, feed_feed]
    apply congrArg (feed X (f j))
    funext k
    rw [put_feed]
    cases k <;> rfl
  exact congrArg (slot X i).comp (iter_uniform _ _ v sq)

end
end Silmaril.Proofs.SSA.HigherEEC.HeapLoops
