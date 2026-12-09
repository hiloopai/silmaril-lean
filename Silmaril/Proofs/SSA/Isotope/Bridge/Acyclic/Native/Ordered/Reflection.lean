module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Reflection.Defs

/-! # Proofs: posetal reflection of the arrow algebra -/

public section

namespace Silmaril.Isotope.Institution.Acyclic.Native.Ordered

open CategoryTheory CategoryTheory.Limits

universe u v w u' v'

/-- Functors out of a discrete category are determined by their objects. -/
theorem reflected_discrete_functor_ext {M D : Type*} [Category* M] [IsDiscrete M]
    [Category* D] {F G : M ⥤ D} (h : ∀ K, F.obj K = G.obj K) : F = G := by
  refine Functor.ext_of_iso (NatIso.ofComponents (fun K => eqToIso (h K)) ?_) h (fun _ => rfl)
  intro K L f
  obtain rfl := obj_ext_of_isDiscrete f
  have hf : f = 𝟙 K := Subsingleton.elim _ _
  subst f
  simp

namespace PreorderedAlgebra

variable {I : Type u} {Sig : Logic.Metatheory.TheoryModel.Signature.{u, v} I}

/-- An element and the representative of its class are mutually `≤`. -/
theorem rel_rep_cls (A : PreorderedAlgebra.{u, v, w} Sig) {i : I} (x : A.toAlgebra.Carrier i) :
    (A.ord i).le x (A.rep (A.cls x)) ∧ (A.ord i).le (A.rep (A.cls x)) x := by
  let _ := A.ord i
  have h : AntisymmRel (· ≤ ·) (A.rep (A.cls x)) x :=
    (toAntisymmetrization_eq (· ≤ ·) _ _).mp (toAntisymmetrization_ofAntisymmetrization _ _)
  exact ⟨h.2, h.1⟩

/-- **The quotient map commutes with every operation**: the operation on
representatives of classes is mutually `≤` with the operation on the elements
(monotonicity in each argument). -/
theorem cls_op (A : PreorderedAlgebra.{u, v, w} Sig) {i : I} (o : Sig.Op i)
    (a : (j : Fin (Sig.arity o)) → A.toAlgebra.Carrier (Sig.argSort o j)) :
    A.cls (A.toAlgebra.op o a) = A.cls (A.toAlgebra.op o (fun j => A.rep (A.cls (a j)))) := by
  let _ := A.ord i
  exact (toAntisymmetrization_eq (· ≤ ·) _ _).mpr
    ⟨A.mono o _ _ (fun j => (rel_rep_cls A (a j)).1), A.mono o _ _ (fun j => (rel_rep_cls A (a j)).2)⟩

/-- Representatives commute with sort casts. -/
theorem rep_cast (A : PreorderedAlgebra.{u, v, w} Sig) {i i' : I} (e : i = i') (x : A.Quot i) :
    A.rep (e ▸ x : A.Quot i') = e ▸ A.rep x := by
  subst e
  rfl

theorem ext {A B : PreorderedAlgebra.{u, v, w} Sig} (h : A.toAlgebra = B.toAlgebra) (hord : HEq A.ord B.ord) :
    A = B := by
  obtain ⟨A, oA, mA⟩ := A
  obtain ⟨B, oB, mB⟩ := B
  dsimp only at h hord
  subst h
  cases hord
  rfl

/-- **The posetal reflection commutes with signature reducts.** -/
theorem reflection_reduct {J' : Type u'} {T : Logic.Metatheory.TheoryModel.Signature.{u', v'} J'}
    (f : Logic.Metatheory.TheoryModel.Signature.Hom Sig T) (A : PreorderedAlgebra.{u', v', w} T) :
    (A.reduct f).reflection = Logic.Metatheory.TheoryModel.OrderedAlgebra.reductObj f A.reflection := by
  refine Refinement.orderedAlgebra_ext ?_ (fun _ => HEq.rfl)
  show (⟨_, _⟩ : Logic.Metatheory.TheoryModel.Algebra Sig) = ⟨_, _⟩
  congr 1
  funext i o a
  show A.cls (A.toAlgebra.op (f.op o) (fun j => (f.argSort o j) ▸ A.rep (a (f.arg o j)))) =
    A.cls (A.toAlgebra.op (f.op o) (fun j => A.rep ((f.argSort o j) ▸ a (f.arg o j))))
  congr 2
  funext j
  exact (rep_cast A (f.argSort o j) _).symm

end PreorderedAlgebra

end Silmaril.Isotope.Institution.Acyclic.Native.Ordered
