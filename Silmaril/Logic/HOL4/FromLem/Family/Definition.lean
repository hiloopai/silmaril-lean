module

public import Silmaril.Logic.HOL4.FromLem.Family.Thms

@[expose] public section

/-! # Conservative ground definitions of specialized closed expressions -/

namespace Silmaril.Logic.HOL4.FromLem.Family

open Lem

variable {F : Core.Fragment} {n : Nat} {a : Core.Ty n} {T : Core.TypeModel}
variable (V : Vocabulary n) (t : Core.Term F Fin.elim0 a)

def body : Term (automatic V t).sig [] (V.ground a) :=
  emit (automatic V t) 0 t (Segment.whole _) (Δ := []) fun i => i.elim0

noncomputable def parent (M : Core.Model F) (δ : Core.TyEnv n) : Model (automatic V t).sig :=
  model (l := automatic V t) (Lem.ToHOL.binding t) M δ

def define (stem : String) : Definition (automatic V t).sig :=
  let l := automatic V t
  let occupied := List.ofFn l.names.key
  let names := Names.allocate "LemGenerated" (by decide) occupied (fun _ : Fin 1 => stem)
  { key := names.key 0, external := names.allowed 0
    fresh := l.names.undeclared l.scheme
      (Names.avoids "LemGenerated" (by decide) occupied (fun _ : Fin 1 => stem) 0)
    scheme := ⟨0, V.ground a, fun i => i.elim0⟩, rhs := body V t }

/-- Read the newly defined symbol in the canonical expansion, transported
back to the Lem result carrier. -/
noncomputable def read (stem : String) (M : Core.Model F) (δ : Core.TyEnv n) : Core.Val δ a :=
  let d := define V t stem
  cast ((congrArg (Value (V.model T δ)) (Fam.subst_ground (V.ground a) Fin.elim0)).trans
    (V.val δ a)) ((d.ref Fin.elim0).closed (d.expand (parent V t M δ)))

variable (stem : String) (M : Core.Model F) (δ : Core.TyEnv n)

theorem body_agrees : HEq ((body V t).closed (parent V t M δ)) (t.value M δ) :=
  eval_emit (l := automatic V t) (Lem.ToHOL.binding t) M δ t 0 (Segment.whole _)
    (fun i r h => by simpa [Lem.ToHOL.binding] using h) _ _ _ (fun i => i.elim0)

theorem meaning_agrees :
    HEq ((define V t stem).meaning (parent V t M δ) Fin.elim0) (t.value M δ) :=
  ((body V t).closed_subst_ground (parent V t M δ) Fin.elim0).trans (body_agrees V t M δ)

theorem defined_value :
    let d := define V t stem
    ∀ X : Model d.target, X.reduct d.inclusion = parent V t M δ →
      (d.equation Fin.elim0).closed X = true →
      HEq ((d.ref Fin.elim0).closed X) (t.value M δ) := by
  intro d X red eq
  apply (heq_of_eq ((d.equation_iff X _).1 eq)).trans
  exact (congrArg (fun Y => HEq (d.meaning Y Fin.elim0) (t.value M δ)) red).mpr (meaning_agrees V t stem M δ)

theorem read_eq : read V t stem M δ = t.value M δ :=
  let d := define V t stem
  eq_of_heq ((cast_heq _ _).trans (defined_value V t stem M δ (d.expand _)
    (d.reduct_expand _) (d.expand_models _ _)))

end Silmaril.Logic.HOL4.FromLem.Family
