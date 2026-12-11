module

public import Silmaril.Logic.Isabelle.HOL.Native.Thms
public import Silmaril.Logic.Lem.Sugar.Operators.Thms

public section

/-! # Native All, Ex and equality for Lem's logical operators

The equivalence belongs to one ground assignment and may change with
that assignment. No constant is allocated for the logical operation.
The operand terms may use any signature. -/

namespace Silmaril.Logic.Lem.ToIsabelle

open Core
open HOLLight (Carrier Eval Value)

universe u

variable {T : TypeModel} {F : Fragment} {M : Model F} {n d : Nat} {γ : Ctx n d}
  {δ : TyEnv n} (xs : Env δ γ) {a : Ty n}
  {sig : HOLLight.Signature} {N : HOLLight.Model.{u} sig} {ρ : HOLLight.TypeValuation.{u}}
  {ν : HOLLight.FreeEnv N ρ} {Γ : List HOLLight.Ty} {η : HOLLight.BoundEnv N ρ Γ}
  {B : HOLLight.Ty} (e : Val δ a ≃ (Value N ρ B).val)
  {p : Val δ a → Bool} {P : HOLLight.Tm} {f : Value N ρ (.arr B .bool)}
  (hp : Eval N ρ ν η P (.arr B .bool) f)
  (hf : ∀ x, p x = true ↔ Carrier.Truth (f (e x)))

include hp hf in
/-- Replace the linked universal quantifier by equality to the constantly
true predicate. The only operand agreement is pointwise. -/
theorem all_eval (Q : Sugar.Full M) :
    Eval N ρ ν η (.all B P) .bool (.up ((Q.all a).eval M δ xs p)) := by
  have eq := (Carrier.truth_all (Value N ρ B) f).trans
    ((e.forall_congr hf).symm.trans (Sugar.eval_all δ xs Q p).symm)
  exact Carrier.bool_ext (q := .up _) eq ▸ Eval.all hp.typing.wf.1 hp

variable (L : Sugar.Library M) (Q : Sugar.LogicAt M a)

theorem unbounded_all :
    ((Sugar.Domain.unbounded Q).every L).eval M δ xs p = true ↔ ∀ x, p x = true :=
  (Sugar.eval_every L δ xs _ p).trans ⟨fun h x => h x trivial, fun h x _ => h x⟩

theorem unbounded_ex :
    ((Sugar.Domain.unbounded Q).someWhere L).eval M δ xs p = true ↔ ∃ x, p x = true :=
  (Sugar.eval_someWhere L δ xs _ p).trans
    ⟨fun ⟨x, _, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, trivial, h⟩⟩

/-- Whole quantifier values in native coordinates. Function arguments
range over the complete predicate space, even for an abstract datatype. -/
theorem every_eq {D : Carrier.{u}} (i : Val δ a ≃ D.val) :
    (i.arrowCongr Equiv.ulift.symm).arrowCongr Equiv.ulift.symm
      (((Sugar.Domain.unbounded Q).every L).eval M δ xs) = Carrier.all D := by
  funext f; apply Carrier.bool_ext
  exact (unbounded_all xs L Q).trans ((i.forall_congr (fun _ => Iff.rfl)).trans (Carrier.truth_all D f).symm)

theorem someWhere_eq {D : Carrier.{u}} (i : Val δ a ≃ D.val) :
    (i.arrowCongr Equiv.ulift.symm).arrowCongr Equiv.ulift.symm
      (((Sugar.Domain.unbounded Q).someWhere L).eval M δ xs) = Carrier.ex D := by
  funext f; apply Carrier.bool_ext
  exact (unbounded_ex xs L Q).trans ((i.exists_congr (fun _ => Iff.rfl)).trans (Carrier.truth_ex D f).symm)

include hp hf in
/-- Also covers the Boolean implementation by enumeration. -/
theorem every_eval :
    Eval N ρ ν η (.all B P) .bool (.up (((Sugar.Domain.unbounded Q).every L).eval M δ xs p)) := by
  have eq := (Carrier.truth_all (Value N ρ B) f).trans
    ((e.forall_congr hf).symm.trans (unbounded_all xs L Q).symm)
  exact Carrier.bool_ext (q := .up _) eq ▸ Eval.all hp.typing.wf.1 hp

include hp hf in
theorem someWhere_eval :
    Eval N ρ ν η (.ex B P) .bool (.up (((Sugar.Domain.unbounded Q).someWhere L).eval M δ xs p)) := by
  have eq := (Carrier.truth_ex (Value N ρ B) f).trans
    ((e.exists_congr hf).symm.trans (unbounded_ex xs L Q).symm)
  exact Carrier.bool_ext (q := .up _) eq ▸ Eval.ex hp.typing.wf.1 hp

/-- Equality on elements of a represented subset only needs injectivity.
This also handles structural products, lists and checked external tests. -/
theorem singleton_eval_of_embedding (i : Val δ a ↪ (Value N ρ B).val) (q : Sugar.EqualityAt M a)
    (s t : Term F γ a) {x y : HOLLight.Tm}
    (hx : Eval N ρ ν η x B (i (s.eval M δ xs))) (hy : Eval N ρ ν η y B (i (t.eval M δ xs))) :
    Eval N ρ ν η (.equal B x y) .bool (.up (((L.singleton q s).app t).eval M δ xs)) := by
  have eq := (Carrier.truth_eq (A := Value N ρ B) _ _).trans
    (i.injective.eq_iff.trans (Sugar.eval_singleton L δ xs q s (t.eval M δ xs)).symm)
  exact Carrier.bool_ext (q := .up _) eq ▸ hx.equal hy

/-- On the full path the source uses Leibniz equality over Boolean
predicates. On Booleans it can use an executable equivalence test. -/
theorem singleton_eval (s t : Term F γ a) {x y : HOLLight.Tm}
    (hx : Eval N ρ ν η x B (e (s.eval M δ xs))) (hy : Eval N ρ ν η y B (e (t.eval M δ xs))) :
    Eval N ρ ν η (.equal B x y) .bool (.up (((L.singleton Q s).app t).eval M δ xs)) :=
  singleton_eval_of_embedding xs L e.toEmbedding Q.equality s t hx hy

end Silmaril.Logic.Lem.ToIsabelle
