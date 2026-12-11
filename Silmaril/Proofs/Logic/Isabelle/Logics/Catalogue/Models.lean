module

public import Silmaril.Logic.Isabelle.Logics.Catalogue.Defs
public import Silmaril.Logic.HOLLight.Consistency

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.Catalogue

open Silmaril.Logic Isabelle Logics Logics.Catalogue
open CategoryTheory Institution
open Institution.Metatheory (HolSig)
open Silmaril.Consequence (DerivationSystem)

universe u

private def HasFact (A : Axioms) (S : HolSig) : Prop :=
  ∃ p ∈ A.obj S, ∃ t, p.val = Pure.Formula.trueprop t

private theorem HasFact.mono {A B : Axioms} {S : HolSig} (h : HasFact A S) (i : A ≤ B) :
    HasFact B S :=
  let ⟨p, hp, ht⟩ := h
  ⟨p, i S hp, ht⟩

private theorem fact {J : Type} {D : DerivationSystem J} {code : J ↪ ℕ} {r j}
    (h : D.Instance r [] j) : HasFact (Ground.axioms D code) Ground.signature :=
  ⟨Ground.sentence code j, Ground.clause_mem _ h le_rfl, _, rfl⟩

private theorem ground_active {J : Type} {D : DerivationSystem J} {code : J ↪ ℕ}
    (h : HasFact (Ground.axioms D code) Ground.signature) :
    HasFact (Ground.axioms D code) Ground.signature ∧
      Nonempty (((rooms.{u} (Ground.axioms D code)).obj Ground.signature).Mod) :=
  ⟨h, ⟨Ground.expand D code (Syntactic.generated (Ground.nativeER D) ∅)⟩⟩

private theorem active_fact (n : Name) :
    HasFact n.axioms n.signature ∧ Nonempty (((rooms.{u} n.axioms).obj n.signature).Mod) := by
  have hol (S : HolSig) : HasFact Logics.HOL.axioms S :=
    ⟨Isabelle.HOL.truthTest S, Isabelle.HOL.Native.includes S (Isabelle.HOL.Rule.refl _ _), _, rfl⟩
  have ifol : HasFact IFOL.axioms Ground.signature :=
    fact (show IFOL.system.Instance .refl [] ⟨1, [], .eq (.var 0) (.var 0)⟩ from ⟨by decide, .refl⟩)
  have fol := ifol.mono IFOL.axioms_le_fol
  have lk0 : HasFact LK0.axioms Ground.signature :=
    fact (D := LK0.FirstOrder.system) (LK0.FirstOrder.Step.refl (k := 1) [] [] [] (.var 0) [])
  have ill : HasFact ILL.Restricted.axioms Ground.signature :=
    fact (D := ILL.restricted) (r := .identity) ⟨by decide, ILL.Step.identity .zero⟩
  have modal (c : Modal0.Calculus) : HasFact (Modal0.axioms c) Ground.signature :=
    fact (D := Modal0.system c) (Modal0.Step.star0 .left)
  cases n with
  | hol => exact ⟨hol _, ⟨Logics.HOL.expand HOLLight.Model.standard⟩⟩
  | holcf =>
    let D := Set (ULift.{u} Nat)
    exact ⟨(hol _).mono HOLCF.nativeHOL_le,
      ⟨HOLCF.expand ⟨HOLCF.domainModel D, HOLCF.domainModel_interprets D⟩⟩⟩
  | ifol => exact ground_active ifol
  | fol => exact ground_active fol
  | zf => exact ground_active (fol.mono ZF.fol_le_axioms)
  | ccl => exact ground_active (fol.mono CCL.fol_le)
  | lcf => exact ground_active (fol.mono LCF.fol_le)
  | lk0 => exact ground_active lk0
  | lk => exact ground_active (lk0.mono LK.lk0_lt.le)
  | illRestricted => exact ground_active ill
  | ill => exact ground_active (ill.mono ILL.Restricted.axioms_lt.le)
  | t => exact ground_active (modal (.regular .t))
  | s4 => exact ground_active (modal (.regular .s4))
  | s43 => exact ground_active (modal .literal)
  | s43Guarded => exact ground_active (modal (.regular .s43))
  | cttProfile w red => exact ground_active (fact (CTT.Step.NF (w := w) (red := red) (Γ := [])))
  | cttFixed D w red =>
    exact ground_active (fact (D := CTT.Uniform.system D w red) (r := .NF) ⟨.NF (Γ := []), trivial⟩)
  | cubeProfile c p => exact ground_active (fact (Cube.Step.start (c := c) (p := p)))

theorem effective (n : Name) :
    (∃ p ∈ n.axioms.obj n.signature, p ∉ (AxiomFamily.semanticClosure Pure.inst.{u} ⊥).obj n.signature) ∧
      Nonempty (((rooms.{u} n.axioms).obj n.signature).Mod) := by
  obtain ⟨⟨p, hp, t, ht⟩, ⟨M⟩⟩ := active_fact.{u} n
  refine ⟨⟨p, hp, ?_⟩, ⟨M⟩⟩
  intro h
  let N : Pure.Model.{u} n.signature := ⟨M.obj.as.object, fun _ => False⟩
  have v : Pure.Valid N p := h (Discrete.mk N) (fun _ h => h.elim)
  have hv := v (fun _ => HOLLight.Carrier.unit)
    (fun _ A => Classical.choice (A.denote _ _).property) (fun _ => False)
  rw [ht] at hv
  exact hv.choose_spec.2

theorem param_not_mem (n : Name) (i : ℕ) :
    (⟨.param i, trivial⟩ : Pure.Sentence n.signature) ∉
      (AxiomFamily.semanticClosure Pure.inst.{u} n.axioms).obj n.signature := by
  intro h
  obtain ⟨M⟩ := (active_fact.{u} n).2
  have d := (AxiomFamily.entails_empty_iff Pure.inst.{u} n.signature n.axioms _).mpr h M
    (fun _ h => h.elim)
  exact d (fun _ => HOLLight.Carrier.unit)
    (fun _ A => Classical.choice (A.denote _ _).property) (fun _ => False)

end Silmaril.Proofs.Logic.Isabelle.Logics.Catalogue
