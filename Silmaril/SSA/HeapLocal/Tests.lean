module

import Silmaril.SSA.HeapLocal.Thms
import Silmaril.SSA.HeapLocal.Structural.Thms

/-! Public clients of both heap representations. -/

open Silmaril.SSA.HeapSlice Silmaril.SSA.HeapLocal
variable {A : Type} [DecidableEq A] [Infinite A] {X Y : Obj A} (b : Bool)

noncomputable example : _root_.SSA.StrongMonad (Obj A) := strongMonad A b

example : parallel b X Y = reverse b X Y := commutative b X Y

example (f : Hom X (T b Y)) (a : T b X) :
    (realise a).bind (realiseK f) = realise (extend f a) :=
  realise_bind a fun x => realises_realise (f x)

example (p : tensor (T false X) (T false Y)) (g : SSA.Heap A) (h : Disjoint p.fp.dom g.dom) :
    (leftFirst (realise p.fst) (realise p.snd)).val (p.fp.union g) ≠ Out.fail :=
  (separate_total p (realises_realise p.fst) (realises_realise p.snd) g h).2

example : (completeElgot A).IsElgot := completeElgot_total A

example (f : K X (plus Y X)) (D : Obj A) :
    ctx D (iter f) = iter (loopCtx D f) := iter_strength D f

example : iter (ret true (injR Y X)) = zero X Y := iter_forever X Y

example (w : SSA.Heap A) (l : A) (hw : l ∉ SSA.Nom.supp w) :
    (allocGlobal (.num 0)).val w = Out.ok {l} (w.set l (.num 0), l) :=
  allocGlobal_at _ w l hw (by simp [SSA.Val.supp_num])

noncomputable example : @CategoryTheory.SymmetricCategory (KleisliObj A b) _ (KleisliTensor.monoidal A b) :=
  KleisliTensor.symmetric A b

noncomputable example : CategoryTheory.Monad (NomSet A) := globalMonad A

example : (Realisation.functor A b).Faithful := inferInstance

example (l : A) :
    Predicate.leftOrder (Predicate.probeObj A) (Predicate.allocObj A) ≠
    Predicate.rightOrder (Predicate.probeObj A) (Predicate.allocObj A) :=
  (Predicate.noncommutative l).2

section
variable {V : Type} [SSA.Nom.Nominal A V]
variable (P Q : Family A (ValueHeap A V))

noncomputable example : SSA.StrongMonad (Family A (ValueHeap A V)) := strongMonad A b (ValueHeap A V)

example : parallel b P Q = reverse b P Q := commutative b P Q

example : (completeElgot A (ValueHeap A V)).IsElgot := completeElgot_total A (ValueHeap A V)

example : (Realisation.functor A b (ValueHeap A V)).Faithful := inferInstance

example (t : tensor (T false P) (T false Q)) (g : ValueHeap A V) (h : Disjoint t.fp.dom g.dom) :
    (leftFirst (realise t.fst) (realise t.snd)).val (t.fp.union g) ≠ Out.fail :=
  (separate_total t (realises_realise t.fst) (realises_realise t.snd) g h).2

example (w : ValueHeap A V) (v : V) (l : A) (hw : l ∉ SSA.Nom.supp w) (hv : l ∉ SSA.Nom.supp v) :
    (Value.allocGlobal A v).val w = Out.ok {l} (w.union (ValueHeap.single l v), l) :=
  Value.allocGlobal_at v w l hw hv

end

section
open Silmaril.SSA.HeapLocal.Algebra CategoryTheory.Limits

example : HasCoequalizers (Alg A (SSA.Heap A) b) := inferInstance

example : HasEqualizers (Alg A (SSA.Heap A) b) := inferInstance

example (P Q : Alg A (SSA.Heap A) b) :
    Bilinear P Q (tensorAlg P Q) (generators P Q) := generators_bilinear P Q

open CategoryTheory

noncomputable example (P Q R : Alg A (SSA.Heap A) b) :
    (tensorAlg P Q ⟶ R) ≃ (P ⟶ homAlg Q R) := closedEquiv P Q R

noncomputable example {V : Type} [SSA.Nom.Nominal A V] (P : Alg A (ValueHeap A V) b) :
    tensorWith P ⊣ internalHom P := tensorAdjunction P

attribute [local instance] Algebra.monoidal Algebra.symmetric Algebra.closed

noncomputable example : MonoidalClosed (Alg A (SSA.Heap A) b) := inferInstance

noncomputable example {V : Type} [SSA.Nom.Nominal A V] :
    SymmetricCategory (Alg A (ValueHeap A V) b) := inferInstance

noncomputable example : (Algebra.free A (SSA.Heap A) b).Braided := freeBraided A (SSA.Heap A) b

example : Algebra.restrict (joinFree b X Y) = parallel b X Y := joinFree_parallel b X Y

noncomputable example (P Q : Alg A (SSA.Heap A) b) :
    (tensorAlg (Free b X) P ⟶ Q) ≃ {f : Hom (tensor X P.A) Q.A // LinearRight X P Q f} :=
  paramEquiv X P Q

end

section
open Silmaril.SSA.HeapLocal.Algebra Silmaril.SSA.HigherEEC.Structural CategoryTheory

noncomputable example (P : Alg A (SSA.Heap A) b) (B : Type) :
    Iso (C := Alg A (SSA.Heap A) b) ((heapBase X b).cop B P) (tensorAlg (values A _ b B) P) :=
  structuralCopower X b B P

noncomputable example {V : Type} [SSA.Nom.Nominal A V] (D : Family A (ValueHeap A V))
    (P Q : Alg A (ValueHeap A V) true) :
    Iso (C := Alg A (ValueHeap A V) true) (homAlg (values A _ true Empty) Q)
      ((heapModel D).toModel.cop Empty (P, Q)).2 :=
  (feedbackCopower D Empty P Q).2

example (P : Alg A (SSA.Heap A) b) (i : ℕ) :
    (structuralPower X b ℕ P).hom ≫ project P i = (heapBase X b).ev ℕ P i :=
  structural_ev X b ℕ P i

end
