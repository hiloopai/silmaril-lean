module

public import Silmaril.SSA.PowersetC1.Defs
import Silmaril.Proofs.SSA.PowersetC1.HeapLaws

/-! Extend the HeapTheory schema calculation in AssertionPowerset.HeapRules
to arbitrary continuations in the larger signature. -/

public section

namespace Silmaril.SSA.PowersetC1

open _root_.SSA SSA.SepAlg AssertionPowerset HeapTheory PowersetComparison

variable (D : Data) [DecidableEq D.Loc] {c : Call D} {L : (sig D).LTy}
  {p q : (spec D c).Point L} {l : D.Loc} {v w : D.Val}

theorem head_op {Γ : Ctx (sig D)} (γ : (spec D c).Env Γ) (f : Kind)
    (a : Tm (sig D) .pure Γ (D.sig.esrc f)) (r : Reg (sig D) (D.sig.etrg f :: Γ) L) :
    Head D ⟨.op (some f) a r, γ, .unit⟩ f ((spec D c).interp.interpP a γ)
      (fun x => ⟨r, (γ, x), .unit⟩) :=
  Proofs.head_op D γ f a r

theorem head_change {f : Kind} {a : D.Input f} {k k' : D.Output f → (spec D c).Point L}
    (s : Relation.EqvGen Spec.Step p q) (h : Head D q f a k)
    (r : ∀ x, Relation.EqvGen Spec.Step (k x) (k' x)) : Head D p f a k' :=
  Proofs.head_change D s h r

theorem uniform_read {k : D.Val → (spec D c).Point L}
    (h : Head D p .read l k) : uniform D c p (k v) {Heap.cell l v} :=
  Proofs.uniform_read D h

theorem uniform_write_same {k : Unit → (spec D c).Point L}
    (h : Head D p .write (l, v) k) : uniform D c p (k ()) {Heap.cell l v} :=
  Proofs.uniform_write_same D h

theorem uniform_write_write {k : Unit → (spec D c).Point L}
    (h : Head D p .write (l, v) (fun _ => q)) (i : Head D q .write (l, w) k) :
    uniform D c p q Set.univ :=
  Proofs.uniform_write_write D h i

theorem uniform_write_free {k : Unit → (spec D c).Point L}
    (h : Head D p .write (l, v) (fun _ => q)) (i : Head D q .free l k) :
    uniform D c p q Set.univ :=
  Proofs.uniform_write_free D h i

theorem uniform_alloc_write {k k' : D.Loc → (spec D c).Point L}
    (h : Head D p .alloc v k) (i : ∀ x, Head D (k x) .write (x, w) (fun _ => k' x))
    (j : Head D q .alloc w k') : uniform D c p q Set.univ :=
  Proofs.uniform_alloc_write D h i j

theorem uniform_alloc_free [Infinite D.Loc] {k : D.Loc → (spec D c).Point L}
    (h : Head D p .alloc v k) (i : ∀ x, Head D (k x) .free x (fun _ => q)) :
    uniform D c p q Set.univ :=
  Proofs.uniform_alloc_free D h i

theorem uniform_commute {f g : Kind} {a : D.Input f} {b : D.Input g}
    {k : D.Output f → (spec D c).Point L} {k' : D.Output g → (spec D c).Point L}
    (m : D.Output f → D.Output g → (spec D c).Point L)
    (e : (D.spec.contract f a).Ghost) (e' : (D.spec.contract g b).Ghost)
    (sep : f.independent g) (h : Head D p f a k) (i : ∀ x, Head D (k x) g b (m x))
    (j : Head D q g b k') (s : ∀ y, Head D (k' y) f a (fun x => m x y)) :
    uniform D c p q (star ((D.spec.contract f a).pre e) ((D.spec.contract g b).pre e')) :=
  Proofs.uniform_commute D m e e' sep h i j s

/-- Even the liberal leaf theory is consistent with every implementation. -/
theorem models_uniform (c : Call D) : (spec D c).Models (uniform D c) :=
  Proofs.models_uniform D c

end Silmaril.SSA.PowersetC1
