module

public import Silmaril.Logic.Isabelle.Logics.ZF.Thms

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.ZF.EmptySet

open Silmaril.Logic.Isabelle.Logics Silmaril.Logic.Isabelle.Logics.ZF
open FOL (Term Formula Seq)
open Silmaril.Logic.Institution.Examples

variable {r : Rule} {p q j : Seq} {k l : ℕ} {Γ : List (Formula k)}

private theorem infer {ps} (h : Step r ps j) (hp : ∀ s ∈ ps, system.derives [] s) :
    system.derives [] j := by
  obtain ⟨ts, ht, rfl⟩ := Silmaril.Consequence.DerivationSystem.exists_trees hp
  exact ⟨.infer r j ts, .infer h ht, rfl⟩

private theorem one (h : Step r [p] j) (hp : system.derives [] p) : system.derives [] j :=
  infer h (List.forall_mem_singleton.mpr hp)

private theorem two (h : Step r [p, q] j) (hp : system.derives [] p) (hq : system.derives [] q) :
    system.derives [] j :=
  infer h (List.forall_mem_cons.mpr ⟨hp, List.forall_mem_singleton.mpr hq⟩)

private theorem head {P : Formula k} : system.derives [] ⟨k, P :: Γ, P⟩ :=
  infer (.fol (.hyp (.head _))) (by simp)

private theorem false_functional (a : Term k) (σ : Fin l → Term k) :
    system.derives [] ⟨k, Γ, functional a .bot σ⟩ := by
  apply one (.fol .allI)
  apply one (.fol .impI)
  apply one (.fol .allI)
  apply one (.fol .allI)
  apply one (.fol .impI)
  exact one (.fol .falseE) (one (.fol .conjunct1) head)

theorem not_mem_false_image (a b : Term k) (σ : Fin l → Term k) :
    system.derives [] ⟨k, Γ, (mem b (primReplace a .bot σ)).neg⟩ := by
  apply one (.fol .impI)
  let Δ := mem b (primReplace a .bot σ) :: Γ
  have hr : system.derives [] ⟨k, Δ, replacement a b .bot σ⟩ :=
    one .replacement (false_functional a σ)
  have he : system.derives [] ⟨k, Δ, .ex (.conj (mem (.var 0) a.shift) .bot)⟩ :=
    two (.fol .mp) (one (.fol .conjunct1) hr) head
  exact two (.fol .exE) he (one (.fol .conjunct2) head)

private def witness : Term 0 := primReplace zero .bot ![]

private theorem shift_witness : witness.shift = primReplace (zero (k := 0)).shift .bot ![] := by
  unfold witness primReplace UFOL.Term.shift
  simp only [UFOL.Term.rename]
  congr 1
  funext i
  have : i = 0 := Fin.eq_zero i
  subst i
  rfl

private theorem empty_image {Δ : List (Formula 1)} :
    system.derives [] ⟨1, Δ, (mem (.var 0) witness.shift).neg⟩ := by
  rw [shift_witness]
  exact not_mem_false_image _ _ _

private theorem eq_zero : system.derives [] ⟨0, [], .eq witness zero⟩ := by
  let t := witness
  let B : Formula 1 := .conj (mem (.var 0) t.shift)
    (.all (.imp (mem (.var 0) (.var 1)) (mem (.var 0) t.shift.shift).neg))
  have hf : system.derives [] ⟨0, [], .disj (.eq t zero) (.ex B)⟩ :=
    infer (.foundation (A := t)) (by simp)
  have he : system.derives [] ⟨0, [.ex B], .eq t zero⟩ := by
    apply one (.fol .falseE)
    apply two (.fol .exE) head
    exact two (.fol .mp) empty_image (one (.fol .conjunct1) head)
  exact infer (.fol .disjE) (List.forall_mem_cons.mpr
    ⟨hf, List.forall_mem_cons.mpr ⟨head, List.forall_mem_singleton.mpr he⟩⟩)

private def emptyBody : Formula 1 := .all (mem (.var 0) (.var 1)).neg

private theorem inst_body (t : Term 0) :
    emptyBody.inst t = .all (mem (.var 0) t.shift).neg := by
  simp only [emptyBody, Formula.inst, Formula.subst, subst_mem]
  rfl

private theorem zero_empty : system.derives [] ⟨0, [], emptyBody.inst zero⟩ := by
  apply two (.fol (.subst emptyBody)) eq_zero
  rw [inst_body]
  exact one (.fol (.allI (k := 0) (Γ := []))) empty_image

theorem no_mem_zero : system.derives [] ⟨0, [], .all (mem (.var 0) zero).neg⟩ := by
  have h := zero_empty
  rw [inst_body] at h
  have hz : (zero (k := 0)).shift = zero := by
    unfold zero UFOL.Term.shift
    simp only [UFOL.Term.rename]
    congr 1
    exact Subsingleton.elim _ _
  rwa [hz] at h

theorem native_emptySet : system.derives [] (judgment [] Silmaril.Logic.SetTheory.Inductive.ZF.emptySet) := by
  exact one (.fol (.exI (P := emptyBody) zero)) zero_empty

end Silmaril.Proofs.Logic.Isabelle.Logics.ZF.EmptySet
