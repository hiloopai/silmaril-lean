module

public import Silmaril.Logic.Isabelle.Logics.IFOL.Kripke.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.IFOL.Kripke

open Silmaril.Logic.Isabelle.Logics Silmaril.Logic.Isabelle.Logics.IFOL
open FOL (Term Formula)

theorem persistent {k} {w v : Bool} (h : w ≤ v) (P : Formula k) :
    forces w P → forces v P := by
  induction P with
  | eq | bot => exact id
  | rel => exact h
  | conj _ _ hi hj => exact fun hp => ⟨hi hp.1, hj hp.2⟩
  | disj _ _ hi hj => exact Or.imp hi hj
  | imp => exact fun hp u hu => hp u (h.trans hu)
  | all _ ih | ex _ ih => exact ih

private theorem forces_subst {k m} (w : Bool) (P : Formula k) (σ : Fin k → Term m) :
    forces w (P.subst σ) ↔ forces w P := by
  induction P generalizing m w <;> simp [forces, Formula.subst, *]

theorem kripkeSound : system.LocallySound valid := by
  rintro _ r ps j ⟨hn, hr⟩ hs
  cases hr <;> simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true] at hs <;> intro w hΓ
  case hyp h => exact hΓ _ h
  case weaken h => exact hs w (fun P hp => hΓ P (h hp))
  case refl => exact trivial
  case subst => simpa only [Formula.inst, forces_subst] using hs.2 w hΓ
  case conjI => exact ⟨hs.1 w hΓ, hs.2 w hΓ⟩
  case conjunct1 => exact (hs w hΓ).1
  case conjunct2 => exact (hs w hΓ).2
  case disjI1 => exact Or.inl (hs w hΓ)
  case disjI2 => exact Or.inr (hs w hΓ)
  case disjE =>
    rcases hs.1 w hΓ with h | h
    · exact hs.2.1 w (List.forall_mem_cons.mpr ⟨h, hΓ⟩)
    · exact hs.2.2 w (List.forall_mem_cons.mpr ⟨h, hΓ⟩)
  case impI =>
    exact fun v hv h => hs v (List.forall_mem_cons.mpr
      ⟨h, fun P hp => persistent hv P (hΓ P hp)⟩)
  case mp => exact hs.1 w hΓ w le_rfl (hs.2 w hΓ)
  case falseE => exact False.elim (hs w hΓ)
  case allI =>
    apply hs w
    simpa only [List.forall_mem_map, Formula.shift, forces_subst] using hΓ
  case spec => exact (forces_subst w _ _).2 (hs w hΓ)
  case exI P t => exact (forces_subst w P _).1 (hs w hΓ)
  case exE =>
    apply (forces_subst w _ (fun i => .var i.succ)).1
    apply hs.2 w
    exact List.forall_mem_cons.mpr ⟨hs.1 w hΓ, by
      simpa only [List.forall_mem_map, Formula.shift, forces_subst] using hΓ⟩
  case classical => exact (hn rfl).elim

theorem not_derives_test : ¬ system.derives [] test := by
  intro d
  have h := Silmaril.Consequence.DerivationSystem.derives_soundFor kripkeSound _ _ d ()
    (fun _ hm => (List.not_mem_nil hm).elim)
  apply Bool.false_ne_true (h false ?_)
  change ∀ P ∈ [test.goal.neg.neg], forces false P
  intro P hp
  obtain rfl := List.mem_singleton.mp hp
  exact fun v _ hv => hv true (fun _ => rfl) rfl

theorem fol_derives_test : FOL.system.derives [] test := by
  let P := test.goal
  let Γ := [P.neg, P.neg.neg]
  let p : FOL.system.Proof := .infer .hyp ⟨0, Γ, P.neg⟩ []
  let q : FOL.system.Proof := .infer .hyp ⟨0, Γ, P.neg.neg⟩ []
  let f : FOL.system.Proof := .infer .mp ⟨0, Γ, .bot⟩ [q, p]
  let t : FOL.system.Proof := .infer .falseE ⟨0, Γ, P⟩ [f]
  refine ⟨.infer .classical test [t], .infer (.classical (P := P) (Γ := [P.neg.neg])) ?_, rfl⟩
  simp only [List.forall_mem_singleton]
  refine .infer .falseE ?_
  simp only [List.forall_mem_singleton]
  refine .infer (.mp (P := P.neg) (Q := .bot)) ?_
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨.infer (.hyp (.tail _ (.head _))) (by simp), .infer (.hyp (.head _)) (by simp)⟩

end Silmaril.Proofs.Logic.Isabelle.Logics.IFOL.Kripke
