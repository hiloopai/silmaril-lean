module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Recurrence
public import Silmaril.Logic.Lem.ToIsabelle.Thms

public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies.Recurrence.Proofs
open Core Elaboration

variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target) (r : Recurrence)
  (M : @Model (Scalar.types base) (r.extended s t))
  (red : @Model.reduct (Scalar.types base) _ _ Hom.left M = (r.parent s t).runtime)

include red in
private theorem sides_iff :
    letI := Scalar.types base
    (r.lhs s t).value M empty = (r.rhs s t).value M empty ↔ M _ (.inr .fresh) empty = r.reference base := by
  let _ := Scalar.types base
  have v : (r.lhs s t).value M empty = M _ (.inr .fresh) empty :=
    eq_of_heq (Ref.eval_term _ _ M empty _)
  rw [← fixed_iff s t r]
  change _ = ((r.body s t).map Hom.left).value M empty ((r.lhs s t).value M empty) ↔ _
  rw [v]
  unfold Term.value
  erw [Term.eval_map, red]
  exact eq_comm

theorem isabelle_iff (N : ToIsabelle.Table (Scalar.types base) (r.extended s t))
    (h : N.reduct Hom.left = ToIsabelle.encodeTable (r.parent s t).runtime) :
    (r.isabelle s t).valid N ↔
      N _ (.inr .fresh) empty = ToIsabelle.nativeEquiv (Scalar.types base) empty r.ty (r.reference base) := by
  let _ := Scalar.types base
  let M := ToIsabelle.decodeTable N
  have red : M.reduct Hom.left = (r.parent s t).runtime := by
    change ToIsabelle.decodeTable (N.reduct Hom.left) = _
    rw [h, ToIsabelle.decodeTable_encodeTable]
  have e := sides_iff s t r M red
  change ToIsabelle.family.holds ⟨_,M⟩ (ToIsabelle.comparison (r.lhs s t) (r.rhs s t)) ↔ _
  erw [ToIsabelle.comparison_iff (r.lhs s t) (r.rhs s t) M]
  rw [← Equiv.symm_apply_eq]
  constructor
  · intro eq; exact e.mp (eq empty _)
  · intro eq δ ρ
    have hd := Subsingleton.elim δ empty
    subst δ
    rw [show ρ = (fun i => i.elim0) from funext fun i => i.elim0]
    exact e.mpr eq

open HOL4.FromLem
include red in
theorem hol4_iff {O : HOL4.TypeOps} {H : HOL4.Signature O} {B : Library O}
    (L : Link B (r.extended s t) H) (X : HOL4.Model H)
    (std : @Standard _ (Scalar.types base) B X.families) (agree : Agrees L M X) :
    (r.hol4 s t L).closed X = true ↔ M _ (.inr .fresh) empty = r.reference base := by
  let _ := Scalar.types base
  have a := closed_agrees std agree Fin.elim0 (r.lhs s t)
  have b := closed_agrees std agree Fin.elim0 (r.rhs s t)
  rw [Subsingleton.elim (HOL4.FromLem.params X.families (Fin.elim0 : Fin 0 → _)) empty] at a b
  rw [← sides_iff s t r M red]
  refine (HOL4.Term.denote_eq_iff _ _ X _).trans ?_
  exact ⟨fun h => eq_of_heq (a.symm.trans ((heq_of_eq h).trans b)),
    fun h => eq_of_heq (a.trans ((heq_of_eq h).trans b.symm))⟩

theorem isabelle_unique (N : ToIsabelle.Table (Scalar.types base) (r.extended s t))
    (red : N.reduct Hom.left = ToIsabelle.encodeTable (r.parent s t).runtime) :
    (r.isabelle s t).valid N ↔ N = ToIsabelle.encodeTable (r.candidate s t (r.reference base)) := by
  constructor
  · intro ok
    have e := (isabelle_iff s t r N red).1 ok
    funext σ c δ
    cases c with
    | inl c => exact congrFun (congrFun (congrFun red σ) c) δ
    | inr c =>
      cases c
      rw [Subsingleton.elim δ empty]
      exact e
  · rintro rfl
    exact (isabelle_iff s t r _ rfl).2 rfl

open HOL4.FromLem.Family
variable (V : Vocabulary 0) (f : Den base r.ty)

theorem slot_agrees : HEq ((r.recursiveSlot s t V).closed (r.groundModel s t V f)) f := by
  let _ := Scalar.types base
  let M := r.candidate s t f
  let u := (r.body s t).map (Hom.left (G := single ⟨0,r.ty⟩))
  let v := r.lhs s t
  have e : v.value M empty = f := eq_of_heq (Ref.eval_term _ _ M empty _)
  let b := ToHOL.binding (r.rhs s t)
  have h : Segment id b.refs 0 (ToHOL.refs u ++ ToHOL.refs v) :=
    fun i x ok => by simpa [b, ToHOL.binding, rhs, ToHOL.refs, u, v] using ok
  apply HEq.trans _ (heq_of_eq e)
  exact eval_emit (l := r.layout s t V) b M empty v _ _ h.right _ _ _ (fun i => i.elim0)

theorem ground_iff : (r.ground s t V).closed (r.groundModel s t V f) = true ↔ f = r.reference base := by
  let _ := Scalar.types base
  let M := r.candidate s t f
  have a := slot_agrees s t r V f
  have b := HOL4.FromLem.Family.body_agrees V (r.rhs s t) M empty
  have e : (r.lhs s t).value M empty = f := eq_of_heq (Ref.eval_term _ _ M empty _)
  change HEq _ (((r.body s t).map Hom.left).value M empty ((r.lhs s t).value M empty)) at b
  rw [e] at b
  unfold Term.value at b
  erw [Term.eval_map] at b
  rw [← fixed_iff s t r]
  refine (HOL4.Term.denote_eq_iff _ _ _ _).trans ?_
  exact ⟨fun h => eq_of_heq (b.symm.trans ((heq_of_eq h.symm).trans a)),
         fun h => eq_of_heq (a.trans ((heq_of_eq h.symm).trans b.symm))⟩

end Silmaril.Logic.Lem.Library.Word.Bodies.Recurrence.Proofs
