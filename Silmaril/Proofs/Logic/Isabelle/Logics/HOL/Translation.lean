module

public import Silmaril.Logic.Isabelle.Logics.HOL.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.HOL

open Silmaril.Logic HOLLight Institution.Metatheory
open Silmaril.Logic.Isabelle.HOL (chain translate)

theorem chain_inj (xs : List Tm) (x : Tm) {ys : List Tm} {y : Tm}
    (h : chain xs x = chain ys y) : xs = ys ∧ x = y := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl, Isabelle.Pure.Formula.trueprop.inj h⟩
    | cons _ _ => cases h
  | cons a xs ih =>
    cases ys with
    | nil => cases h
    | cons b ys =>
      obtain ⟨hab, he⟩ := Isabelle.Pure.Formula.imp.inj h
      obtain ⟨rfl, rfl⟩ := ih he
      exact ⟨congrArg (· :: xs) (Isabelle.Pure.Formula.trueprop.inj hab), rfl⟩

theorem translate_injective {S : HolSig} : Function.Injective (@translate S) := by
  rintro ⟨A, p, _, _⟩ ⟨B, q, _, _⟩ e
  obtain ⟨hs, rfl⟩ := chain_inj A.toList p (congrArg Subtype.val e)
  have h : A = B := Finset.ext fun t => by
    rw [← Finset.mem_toList, ← Finset.mem_toList, hs]
  cases h
  rfl

open Silmaril.Logic.Isabelle.Logics.HOL (inst fromNative)
open CategoryTheory Isabelle

universe u

variable {S : HolSig}

theorem param_not_mem (n : ℕ) :
    (⟨.param n, trivial⟩ : Pure.Sentence S) ∉ Set.range (@translate S) := by
  rintro ⟨s, e⟩
  have h : Isabelle.HOL.chain s.hyps.toList s.concl = .param n := congrArg Subtype.val e
  generalize s.hyps.toList = xs at h
  cases xs <;> cases h

theorem fromNative_not_isIso : ¬ IsIso fromNative.{u} := by
  intro h
  let : Category.{0} inst.{u}.Sign := inst.{u}.cat
  let S : HolSig := ⟨⟨[], []⟩⟩
  let p : Pure.Sentence S := ⟨.param 0, trivial⟩
  have e := congrArg (fun f : inst.{u} ⟶ inst.{u} => ((f.ρ.app S).sen p).val)
    (IsIso.inv_hom_id fromNative.{u})
  exact param_not_mem 0 ⟨((inv fromNative.{u}).ρ.app S).sen p, Subtype.ext e⟩

end Silmaril.Proofs.Logic.Isabelle.Logics.HOL
