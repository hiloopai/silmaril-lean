module

public import Silmaril.SSA.PowersetC1.Defs

/-! Extend the HeapTheory schema calculation in AssertionPowerset.HeapRules
to arbitrary continuations in the larger signature. -/

public section

namespace Silmaril.SSA.PowersetC1.Proofs

open _root_.SSA SSA.SepAlg AssertionPowerset HeapTheory PowersetComparison

variable (D : Data) [DecidableEq D.Loc] {c : Call D} {L : (sig D).LTy}
  {p q : (spec D c).Point L} {l : D.Loc} {v w : D.Val}

theorem head_op {Γ : Ctx (sig D)} (γ : (spec D c).Env Γ) (f : Kind)
    (a : Tm (sig D) .pure Γ (D.sig.esrc f)) (r : Reg (sig D) (D.sig.etrg f :: Γ) L) :
    Head D ⟨.op (some f) a r, γ, .unit⟩ f ((spec D c).interp.interpP a γ)
      (fun x => ⟨r, (γ, x), .unit⟩) := by
  intro d
  rw [value (C := spec D c) (spec D d).impl.eop a γ]
  rfl

private theorem steps (d : Call D) (s : Relation.EqvGen Spec.Step p q) :
    under D d p = under D d q := by
  induction s with
  | rel _ _ h => exact congrArg Prod.fst (Spec.step_eval (step (C := spec D c) (spec D d).impl.eop h))
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h k => exact h.trans k

theorem head_change {f : Kind} {a : D.Input f} {k k' : D.Output f → (spec D c).Point L}
    (s : Relation.EqvGen Spec.Step p q) (h : Head D q f a k)
    (r : ∀ x, Relation.EqvGen Spec.Step (k x) (k' x)) : Head D p f a k' := by
  intro d
  rw [steps D d s, h d]
  exact congrArg (seq _) (funext fun x => steps D d (r x))

theorem uniform_read {k : D.Val → (spec D c).Point L}
    (h : Head D p .read l k) : uniform D c p (k v) {Heap.cell l v} := by
  rintro d _ rfl g u j
  rw [h d, (Heap.union_cell.mp j).2]
  exact Heap.read_known (Heap.get_put ..) _

theorem uniform_write_same {k : Unit → (spec D c).Point L}
    (h : Head D p .write (l, v) k) : uniform D c p (k ()) {Heap.cell l v} := by
  rintro d _ rfl g u j
  rw [h d, (Heap.union_cell.mp j).2]
  exact Heap.write_same (Heap.get_put g l (some v)) (under D d (k ()))

theorem uniform_write_write {k : Unit → (spec D c).Point L}
    (h : Head D p .write (l, v) (fun _ => q)) (i : Head D q .write (l, w) k) :
    uniform D c p q Set.univ := by
  intro d
  simp only [h d, i d]
  change Agree _ (seq (Heap.write l v) (fun _ => seq (Heap.write l w) _)) _
  rw [← seq_assoc, Heap.write_write]
  exact fun _ _ _ _ _ => rfl

theorem uniform_write_free {k : Unit → (spec D c).Point L}
    (h : Head D p .write (l, v) (fun _ => q)) (i : Head D q .free l k) :
    uniform D c p q Set.univ := by
  intro d
  simp only [h d, i d]
  change Agree _ (seq (Heap.write l v) (fun _ => seq (Heap.free l) _)) _
  rw [← seq_assoc, Heap.write_free]
  exact fun _ _ _ _ _ => rfl

theorem uniform_alloc_write {k k' : D.Loc → (spec D c).Point L}
    (h : Head D p .alloc v k) (i : ∀ x, Head D (k x) .write (x, w) (fun _ => k' x))
    (j : Head D q .alloc w k') : uniform D c p q Set.univ := by
  intro d
  rw [h d, funext (fun x => i x d), j d]
  exact fun _ _ _ u _ => congrFun (Heap.alloc_write v w (fun x => under D d (k' x))) u

theorem uniform_alloc_free [Infinite D.Loc] {k : D.Loc → (spec D c).Point L}
    (h : Head D p .alloc v k) (i : ∀ x, Head D (k x) .free x (fun _ => q)) :
    uniform D c p q Set.univ := by
  intro d
  rw [h d, funext (fun x => i x d)]
  change Agree _ (seq (Heap.alloc v) (fun x => seq (Heap.free x) (fun _ => under D d q))) _
  rw [← seq_assoc, Heap.alloc_free, ret_seq]
  exact fun _ _ _ _ _ => rfl

theorem uniform_commute {f g : Kind} {a : D.Input f} {b : D.Input g}
    {k : D.Output f → (spec D c).Point L} {k' : D.Output g → (spec D c).Point L}
    (m : D.Output f → D.Output g → (spec D c).Point L)
    (e : (D.spec.contract f a).Ghost) (e' : (D.spec.contract g b).Ghost)
    (sep : f.independent g) (h : Head D p f a k) (i : ∀ x, Head D (k x) g b (m x))
    (j : Head D q g b k') (s : ∀ y, Head D (k' y) f a (fun x => m x y)) :
    uniform D c p q (star ((D.spec.contract f a).pre e) ((D.spec.contract g b).pre e')) := by
  intro d
  rw [h d, funext (fun x => i x d), j d, funext (fun y => s y d)]
  exact independent D _ _ _ _ e e' sep _ fun x y => under D d (m x y)

private theorem same_env {Γ : Ctx (sig D)} (γ : (spec D c).Env Γ) :
    env (C := spec D c) (spec D c).impl.eop γ = γ := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih => exact Prod.ext (ih γ.1) rfl

private theorem unchanged (p : (spec D c).Point L) : under D c p = p.eval.1 := by
  unfold under point
  rw [same_env]

theorem models_uniform (c : Call D) : (spec D c).Models (uniform D c) := by
  intro L p q F h
  have e := h c
  rwa [unchanged, unchanged] at e

end Silmaril.SSA.PowersetC1.Proofs
