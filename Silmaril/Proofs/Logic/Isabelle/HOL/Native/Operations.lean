module

public import Silmaril.Logic.Isabelle.HOL.Native.Defs

public section

namespace Silmaril.Logic.Isabelle.HOL.Native.Proofs

open HOLLight

universe u

theorem conj_eq (p q : Carrier.bool.{u}) : conj p q = Carrier.conj p q := by
  apply Carrier.bool_ext
  simp only [conj, Carrier.truth_all, Carrier.truth_imp, Carrier.truth_conj]
  exact ⟨fun k => ⟨k p (fun hp _ => hp), k q (fun _ hq => hq)⟩,
    fun h _ r => r h.1 h.2⟩

theorem eq_false (p : Carrier.bool.{u}) : p = Carrier.falsity ↔ ¬ Carrier.Truth p :=
  ⟨fun h => h.symm ▸ Carrier.not_truth_falsity, fun h => Carrier.bool_ext (by simp [h])⟩

theorem branches_iff (A : Carrier.{u}) (p : Carrier.bool.{u}) (x y z : A) :
    Carrier.Truth (branches A p x y z) ↔ z = if p.down then x else y := by
  simp only [branches, conj_eq, Carrier.truth_conj, Carrier.truth_imp, Carrier.truth_eq]
  erw [Carrier.eq_truth_iff p, eq_false p]
  unfold Carrier.Truth
  cases p.down <;> simp

theorem if_eq (A : Carrier.{u}) (p : Carrier.bool.{u}) (x y : A) :
    Carrier.choose A (branches A p x y) = if p.down then x else y :=
  (branches_iff A p x y _).mp (Carrier.choose_spec _ ((branches_iff A p x y _).mpr rfl))

variable {sig : Signature} {Γ : List Ty} {A : Ty} {p q x y : Tm}

theorem typedAnd (hp : HasType sig Γ p .bool) (hq : HasType sig Γ q .bool) :
    HasType sig Γ (andTerm p q) .bool :=
  .all trivial (.lam trivial (((hp.weaken _).imp ((hq.weaken _).imp (.bvar rfl trivial))).imp
    (.bvar rfl trivial)))

theorem typedIf (hp : HasType sig Γ p .bool) (hx : HasType sig Γ x A) (hy : HasType sig Γ y A) :
    HasType sig Γ (ifTerm A p x y) A := by
  have hz : HasType sig (A :: Γ) (.bvar 0) A := .bvar rfl hx.wf
  exact .select hx.wf (.lam hx.wf (typedAnd
    ((HasType.equal (A := .bool) trivial (hp.weaken A) .truth).imp (.equal hx.wf hz (hx.weaken A)))
    ((HasType.equal (A := .bool) trivial (hp.weaken A) .falsity).imp (.equal hx.wf hz (hy.weaken A)))))

variable {M : Model.{u} sig} {ρ : TypeValuation.{u}} {ν : FreeEnv M ρ}
  {η : BoundEnv M ρ Γ} {b c : Carrier.bool.{u}} {s t : Value M ρ A}

theorem evalAnd (hp : Eval M ρ ν η p .bool b) (hq : Eval M ρ ν η q .bool c) :
    Eval M ρ ν η (andTerm p q) .bool (conj b c) := by
  apply Eval.all (A := .bool) trivial
  apply Eval.lam (A := .bool) trivial
  intro r
  have hr : Eval M ρ ν (η.extend r) (.bvar 0) .bool r := .bvar _ rfl trivial
  exact ((hp.weaken r).imp ((hq.weaken r).imp hr)).imp hr

theorem evalIf (hp : Eval M ρ ν η p .bool b) (hx : Eval M ρ ν η x A s) (hy : Eval M ρ ν η y A t) :
    Eval M ρ ν η (ifTerm A p x y) A (if b.down then s else t) := by
  rw [← if_eq (Value M ρ A)]
  apply Eval.select
  apply Eval.lam hx.typing.wf
  intro z
  have hz : Eval M ρ ν (η.extend z) (.bvar 0) A z := .bvar _ rfl hx.typing.wf
  exact evalAnd (((hp.weaken z).equal .truth).imp (hz.equal (hx.weaken z)))
    (((hp.weaken z).equal .falsity).imp (hz.equal (hy.weaken z)))

end Silmaril.Logic.Isabelle.HOL.Native.Proofs
