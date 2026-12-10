module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Defs
public import Silmaril.Logic.Lem.Development.Coverage.Thms
public import Silmaril.Logic.Lem.Development.Primitives.Reinterpret
import Silmaril.Proofs.Logic.Lem.Standard.VerifiedTargets.History

/-! # Eliminating ordinary definitions across primitive batches -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets

open Core Directives Development
open Elaboration (World Extension)

variable {u v : World} (e : Extension u v) {n d : Nat} {Γ : Ctx n d} {a : Ty n}

theorem keep_injective (retain : Selection) (s : Scheme) : Function.Injective (keep e (.id _) retain s) :=
  Proofs.keep_injective e retain _ (fun _ => Function.injective_id) s

variable {P : InstallPolicy} {C : Contract u.frag} {T : TypeModel} {M : Model v.frag}
  (adm : Interpretation.mk T M ∈ (follow P e C).admitted)

include adm in
/-- The final model need not be the designated runtime. Primitive values
can depend on earlier definitions, as specified by the installation policy. -/
theorem represents (retain : Selection) :
    Inline.Represents (templates (n := n) e Term.global retain) M (M.reduct (keep e (.id _) retain)) :=
  Proofs.represents e P C ⟨T, M⟩ retain adm (.id _) Term.global (fun _ _ => rfl)

include adm in
theorem residual_eval (t : Term v.frag Γ a) (δ : TyEnv n) (ρ : Env δ Γ) :
    (residual e t).eval (M.reduct (includeImports e)) δ ρ = t.eval M δ ρ :=
  Inline.eval_expand M δ (represents e adm primitivesOnly) t ρ

include adm in
theorem unfold_eval (retain : Selection) (t : Term v.frag Γ a) (δ : TyEnv n) (ρ : Env δ Γ) :
    (unfoldTerm e retain t).eval M δ ρ = t.eval M δ ρ :=
  (Term.eval_map _ M δ _ ρ).trans (Inline.eval_expand M δ (represents e adm retain) t ρ)

theorem holds_iff {N : Interpretation v.frag} (h : N ∈ (follow P e C).admitted)
    (p : Sentence v.frag) :
    (reduce e p).holds (N.reduct (includeImports e)) ↔ p.holds N :=
  forall_congr' fun δ => forall_congr' fun ρ =>
    iff_of_eq (congrArg (· = true) (residual_eval e h p.body δ ρ))

/-- Compare only instances in the residual. The two models may admit
different primitive contracts, but both satisfy the checked definitions. -/
theorem holds_of_covers {Q : InstallPolicy} {B : Contract u.frag} {A N : Interpretation v.frag}
    (hA : A ∈ (follow P e C).admitted) (hN : N ∈ (follow Q e B).admitted)
    (p : Sentence v.frag)
    (covers : CoversInstances (reduce e p) (A.reduct (includeImports e)) (N.reduct (includeImports e))) :
    p.holds A → p.holds N :=
  fun hp => (holds_iff e hN p).mp (covers.holds ((holds_iff e hA p).mpr hp))

theorem restore_reduct {N : Interpretation v.frag} (h : N ∈ (follow P e C).admitted) :
    restore e (N.reduct (includeImports e)) = N := by
  apply congrArg (Interpretation.mk N.types)
  let _ := N.types; funext s c δ
  exact (residual_eval e h _ δ _).trans (eq_of_heq ((Ref.mk s c Ty.param).eval_term s.body.subst_id N.terms δ _))

/-- No two admitted expansions of the same primitive table can disagree. -/
theorem reduct_injOn : Set.InjOn (Interpretation.reduct (includeImports e)) (follow P e C).admitted :=
  fun _ hM _ hN eq => (restore_reduct e hM).symm.trans ((congrArg _ eq).trans (restore_reduct e hN))

/-- Any input table has an expansion satisfying all ordinary definitions.
Here primitive installations have no additional constraints. -/
theorem restore_free (I : Interpretation (Imports e)) :
    restore e I ∈ (follow (fun _ => ⟨Set.univ, ∅⟩) e ⟨Set.univ, ∅⟩).admitted ∧
      (restore e I).reduct (includeImports e) = I := by
  obtain ⟨M, h, eq⟩ := Proofs.expand e ⟨Set.univ, ∅⟩ (Hom.id _) (T := I.types)
    (fun m => ⟨m, ⟨Set.mem_univ _, fun _ hp => hp.elim⟩, rfl⟩) I.terms
  have hr : (Interpretation.mk I.types M).reduct (includeImports e) = I := congrArg _ eq
  rw [← hr, restore_reduct e h]; exact ⟨h, rfl⟩

/-- Only the contracts can obstruct expansion. The reconstructed tables
supply all intermediate definitions and are unique whenever admitted. -/
theorem expands_iff (I : Interpretation (Imports e)) :
    (∃ N ∈ (follow P e C).admitted, N.reduct (includeImports e) = I) ↔
      restore e I ∈ (follow P e C).admitted :=
  ⟨fun ⟨_, h, eq⟩ => by rwa [← eq, restore_reduct e h],
   fun h => ⟨_, h, (restore_free e I).2⟩⟩

/-- The backward coverage test searches over primitive tables alone.
Additional joint target requirements may be put in `Q`. -/
theorem canExtend_iff_inputs (Q : Set (Interpretation v.frag)) (A : Interpretation u.frag) :
    A ∈ C.admitted ∩ canExtend P e Q ↔
      ∃ I, restore e I ∈ (follow P e C).admitted ∩ Q ∧ (restore e I).reduct e.hom = A := by
  rw [← canExtend_image P e C Q]
  exact ⟨fun ⟨N, h, eq⟩ => ⟨N.reduct (includeImports e), by rw [restore_reduct e h.1]; exact ⟨h, eq⟩⟩,
    fun ⟨I, h, eq⟩ => ⟨restore e I, h, eq⟩⟩

/-- All premises must be transferable to the same reference model.
Coverage for the conclusion runs in the opposite direction. -/
theorem entails_of_inputs {Q : InstallPolicy} {B : Contract u.frag}
    (ps : Set (Sentence v.frag)) (q : Sentence v.frag)
    (cover : ∀ N ∈ (follow Q e B).admitted, ∃ A ∈ (follow P e C).admitted,
      (∀ p ∈ ps, CoversInstances (reduce e p) (N.reduct (includeImports e)) (A.reduct (includeImports e))) ∧
      CoversInstances (reduce e q) (A.reduct (includeImports e)) (N.reduct (includeImports e)))
    (h : (Development.plain.room ⟨v, follow P e C⟩).Entails ps q) :
    (Development.plain.room ⟨v, follow Q e B⟩).Entails ps q := by
  intro N hn
  obtain ⟨A, hA, back, goal⟩ := cover N.val N.property
  exact holds_of_covers e hA N.property q goal
    (h ⟨A, hA⟩ fun p hp => holds_of_covers e N.property hA p (back p hp) (hn p hp))

end Silmaril.Logic.Lem.Standard.VerifiedTargets
