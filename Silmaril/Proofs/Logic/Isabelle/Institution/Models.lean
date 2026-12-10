module

public import Silmaril.Logic.Isabelle.Institution.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Institution

open CategoryTheory
open Silmaril.Logic.HOLLight Silmaril.Logic.Isabelle
open Silmaril.Logic.Institution.Metatheory (HolSig)

universe u

variable {S : HolSig}

private theorem holds_imp (M : Model.{u} S.sig) (ρ : TypeValuation.{u}) (ν : FreeEnv M ρ)
    {p q : Tm} (hp : HasType S.sig [] p .bool) (hq : HasType S.sig [] q .bool) :
    Holds M ρ ν (Tm.imp p q) ↔ (Holds M ρ ν p → Holds M ρ ν q) := by
  obtain ⟨x, hx⟩ := hp.eval_exists M ρ ν BoundEnv.empty
  obtain ⟨y, hy⟩ := hq.eval_exists M ρ ν BoundEnv.empty
  have truth {t : Tm} {b : Carrier.bool.{u}} (ht : Eval M ρ ν BoundEnv.empty t .bool b) :
      Holds M ρ ν t ↔ Carrier.Truth b :=
    ⟨fun ⟨_, h, hb⟩ => h.unique ht ▸ hb, fun hb => ⟨b, ht, hb⟩⟩
  rw [truth (hx.imp hy), truth hx, truth hy]
  exact Carrier.truth_imp x y

theorem expand_models (M : Model.{u} S.sig) :
    Discrete.mk (HOL.expand M) ∈ (Pure.room S).modelsOf (HOL.axioms.obj S) := by
  rintro ⟨p, hp⟩ hr ρ ν π
  change HOL.Rule p at hr
  cases hr with
  | refl A t =>
    have heq : HasType S.sig [] (Tm.equal A t t) .bool := hp
    obtain ⟨_, ht⟩ := heq.equal_inv.1.eval_exists M ρ ν BoundEnv.empty
    exact Holds.equal ht ht rfl
  | eqReflection => exact Holds.equal_iff.mp
  | impI => exact (holds_imp M ρ ν hp.1.1 hp.1.2).mpr
  | mp => exact (holds_imp M ρ ν hp.2.1 hp.2.2).mp

/-- Two closed instances suffice to determine the judgment on both booleans. -/
theorem judge_eq_truth (M : Pure.Model.{u} S)
    (hM : Discrete.mk M ∈ (Pure.room S).modelsOf (HOL.axioms.obj S)) :
    M.judge = Carrier.Truth := by
  let ρ : TypeValuation.{u} := fun _ => Carrier.unit
  let ν : FreeEnv M.object ρ := fun _ A => Classical.choice (A.denote M.object.toTypeModel ρ).property
  let π : Nat → Prop := fun _ => True
  have ht : Eval M.object ρ ν BoundEnv.empty Tm.truth .bool Carrier.truth := Eval.truth
  have hf : Eval M.object ρ ν BoundEnv.empty Tm.falsity .bool Carrier.falsity := Eval.falsity
  have pos : M.judge Carrier.truth := by
    let t : Pure.Sentence S := ⟨.trueprop Tm.truth, HasType.truth⟩
    obtain ⟨b, hb, hj⟩ := hM t (HOL.Rule.refl _ _) ρ ν π
    exact hb.unique ht ▸ hj
  have ne : Carrier.truth.{u} ≠ Carrier.falsity :=
    fun h => Carrier.not_truth_falsity (h ▸ Carrier.truth_truth)
  let test := Tm.equal .bool Tm.truth Tm.falsity
  let b := Carrier.eq Carrier.bool.{u} Carrier.truth Carrier.falsity
  have neg : ¬ M.judge b := by
    intro hj
    let r : Pure.Sentence S :=
      ⟨.imp (.trueprop test) (.eq .bool Tm.truth Tm.falsity),
        HasType.equal trivial HasType.truth HasType.falsity, HasType.truth, HasType.falsity⟩
    obtain ⟨_, hx, hy⟩ := hM r (HOL.Rule.eqReflection _ _ _) ρ ν π ⟨_, ht.equal hf, hj⟩
    exact ne ((ht.unique hx).trans (hy.unique hf))
  funext x
  apply propext
  by_cases hx : Carrier.Truth x
  · exact iff_of_true ((Carrier.eq_truth_iff x).mpr hx ▸ pos) hx
  · have eq : x = b := Carrier.bool_ext (iff_of_false hx (fun hb => ne ((Carrier.truth_eq _ _).mp hb)))
    exact iff_of_false (eq ▸ neg) hx

end Silmaril.Proofs.Logic.Isabelle.Institution
