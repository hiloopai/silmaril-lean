module

public import Silmaril.Logic.Lem.Elaboration.Code.Formals

/-! # Exact instances of an inferred type with a rigid parameter prefix -/

public section
namespace Silmaril.Logic.Lem.Elaboration.Proofs
open Core Inference Annotation
open Inference.Pattern (decode)
variable {n m k : Nat}

private theorem subst_decode (p : Pattern n) (δ : Fin n → Ty m) (ρ : Nat → Ty m) (σ : Fin m → Ty k) :
    (decode δ ρ p).subst σ = decode (fun i => (δ i).subst σ) (fun i => (ρ i).subst σ) p := by
  induction p with
  | var _ => rfl
  | con h ts ih =>
    cases h <;> simp only [decode, Pattern.applyHead, Ty.subst, nominalArgs_eq, mappedArgs_eq, ih]

private theorem instances (ps : List String) (p : Pattern ps.length) (δ : Fin ps.length → Ty m) (t : Ty m) :
    let xs := p.vars.eraseDups
    (∃ σ, (∀ i, σ (writtenSlot ps xs.length i) = δ i) ∧ (quantifyFormals ps p xs).subst σ = t) ↔
      ∃ ρ, decode δ ρ p = t := by
  let xs := p.vars.eraseDups
  constructor
  · rintro ⟨σ, written, eq⟩
    simp only [quantifyFormals, subst_decode, Ty.subst, written] at eq
    exact ⟨_, eq⟩
  · rintro ⟨ρ, rfl⟩
    let σ := fun i : Fin (ps ++ inferredNames xs.length).length =>
      if h : i.val < ps.length then δ ⟨i.val, h⟩ else
        ρ (xs[i.val - ps.length]'(by have := i.isLt; simp [inferredNames] at this; omega))
    have fixed : ∀ i, σ (writtenSlot ps xs.length i) = δ i := by simp [σ, writtenSlot]
    refine ⟨σ, fixed, ?_⟩
    change (quantifyFormals ps p xs).subst σ = _
    simp only [quantifyFormals, subst_decode, Ty.subst, fixed]
    apply (Pattern.decode_eq_iff ..).mpr
    intro x hx
    have lt : xs.idxOf x < xs.length := List.idxOf_lt_length_iff.mpr (List.mem_eraseDups.mpr hx)
    have fresh : ¬ ps.length + xs.idxOf x < ps.length := by omega
    simp [Pattern.quantify, lt, Ty.subst, σ, freshSlot, fresh, List.getElem_idxOf]

theorem formal_instances (ps : List String) (p : Pattern ps.length) (δ : Fin ps.length → Ty m)
    {eqs : Equations (@Head.arity ps.length)} {μ} (h : solve eqs = some μ) (t : Ty m) :
    let a := p.subst μ
    let xs := a.vars.eraseDups
    (∃ σ, (∀ i, σ (writtenSlot ps xs.length i) = δ i) ∧ (quantifyFormals ps a xs).subst σ = t) ↔
      ∃ τ ρ, Solves τ eqs ∧ decode δ ρ (p.subst τ) = t := by
  dsimp only
  refine (instances ps (p.subst μ) δ t).trans ?_
  constructor
  · rintro ⟨ρ, eq⟩
    exact ⟨μ, ρ, solve_sound h, eq⟩
  · rintro ⟨τ, ρ, solved, eq⟩
    rw [← (solve_principal h).2 τ solved, Mono.subst_seq, Pattern.decode_subst] at eq
    exact ⟨_, eq⟩

section Domain
open PartialDomain
variable {ns : Namespace} {ps : List String} {t : Surface.Ty} (u : Template ns ps t) (start : Nat)

theorem fits_closed (a : Ty ps.length) (h : written t = []) : FitsIn ns ps t a ↔ Fits ns t a := by
  constructor
  · rintro ⟨clear, p, σ, _, eq⟩
    exact ⟨clear, p.sig, by simpa [h] using p.formed, σ, eq⟩
  · rintro ⟨clear, sig, formed, σ, eq⟩
    let p : Template ns ps t := ⟨sig, by simpa [h] using formed, by simp [h]⟩
    exact ⟨clear, p, σ, by simp [Template.Fixed, h], eq⟩

private def slots (ρ : Nat → Ty ps.length) (i : Fin u.sig.params.length) : Ty ps.length :=
  if h : i.val < (written t).length then .param (u.rigid i h)
  else ρ (start + (i.val - (written t).length))

private theorem decode_domain (ρ : Nat → Ty ps.length) :
    Pattern.decode Ty.param ρ (u.pattern start) = u.sig.result.subst (slots u start ρ) := by
  rw [Template.pattern, Pattern.decode_encode]
  congr 1
  funext i
  unfold slots
  split <;> rfl

theorem template_instances (a : Ty ps.length) :
    (∃ ρ, Pattern.decode Ty.param ρ (u.pattern start) = a) ↔
      ∃ σ, u.Fixed σ ∧ u.sig.result.subst σ = a := by
  simp only [decode_domain]
  constructor
  · rintro ⟨ρ, eq⟩
    refine ⟨slots u start ρ, ?_, eq⟩
    intro i
    split <;> simp_all only [slots, dite_true]
  · rintro ⟨σ, fixed, eq⟩
    let ρ := fun x =>
      if h : x - start + (written t).length < u.sig.params.length then
        σ ⟨x - start + (written t).length, h⟩ else a
    have same : slots u start ρ = σ := by
      funext i
      unfold slots
      split
      · rename_i h
        exact ((dite_eq_left h) ▸ fixed i).symm
      · rename_i h
        have index : start + (i.val - (written t).length) - start + (written t).length = i.val := by omega
        simp only [ρ, index, i.isLt, dite_true]
    exact ⟨ρ, same ▸ eq⟩

theorem holes_eq (ρ τ : Nat → Ty ps.length)
    (inj : Function.Injective (fun σ : Fin u.sig.params.length → Ty ps.length => u.sig.result.subst σ)) :
    Pattern.decode Ty.param ρ (u.pattern start) = Pattern.decode Ty.param τ (u.pattern start) ↔
      ∀ i : Fin u.holes, ρ (start + i.val) = τ (start + i.val) := by
  simp only [decode_domain]
  constructor
  · intro eq j
    let i : Fin u.sig.params.length :=
      ⟨(written t).length + j.val, by have := j.isLt; unfold Template.holes at this; omega⟩
    have h := congrFun (inj eq) i
    have hole : ¬ i.val < (written t).length := by simp [i]
    simp only [slots, dite_eq_right hole] at h
    simpa [i] using h
  · intro eq
    congr 1
    funext i
    simp only [slots]
    split
    · rfl
    · exact eq ⟨i.val - (written t).length, by unfold Template.holes; omega⟩

end Domain

variable {d : Nat}

theorem slot_context {ls : List String} {ts : List (Ty n)} {a : Ty n} {i}
    (h : ascriptionSlot ts (withAscriptions ls ts).length a = some i) :
    constraintContext ls ts i = Pattern.encode Pattern.rigid (.arr a a) := by
  obtain ⟨j, hj, result⟩ := Option.bind_eq_some_iff.mp h
  have size : (withAscriptions ls ts).length = ls.length + ts.length := by simp [withAscriptions]
  have fit : ts.length ≤ (withAscriptions ls ts).length := by omega
  simp only [dite_eq_left fit, pure, Option.some.injEq] at result
  have offset : i.val = ls.length + j.val := by rw [← result]; simp [size]
  have same := (List.finIdxOf?_eq_some_iff.mp hj).1
  change ts[j.val] = a at same
  have tail : ¬ i.val < ls.length := by omega
  rw [constraintContext, slotContext, dite_eq_right tail]
  simp [offset, same, Pattern.encode]

theorem inner_context {ls : List String} {ts : List (Nat × Pattern n)} {pos} {i}
    (h : ascriptionSlot (ts.map Prod.fst) (withAscriptions ls ts).length pos = some i) :
    ∃ a, (pos, a) ∈ ts ∧ slotContext ls ts Prod.snd i = Pattern.arrow a a := by
  obtain ⟨j, hj, result⟩ := Option.bind_eq_some_iff.mp h
  have size : (withAscriptions ls ts).length = ls.length + ts.length := by simp [withAscriptions]
  have fit : (ts.map Prod.fst).length ≤ (withAscriptions ls ts).length := by simp [size]
  simp only [dite_eq_left fit, pure, Option.some.injEq] at result
  have offset : i.val = ls.length + j.val := by rw [← result]; simp [size]
  have bound : j.val < ts.length := by simpa using j.isLt
  have same : (ts[j.val]).1 = pos := by
    simpa using (List.finIdxOf?_eq_some_iff.mp hj).1
  refine ⟨ts[j.val].2, ?_, ?_⟩
  · rw [← same]; exact List.getElem_mem bound
  · have tail : ¬ i.val < ls.length := by omega
    rw [slotContext, dite_eq_right tail]
    simp [offset]

theorem slot_push {α : Type} [BEq α] {ts : List α} {a : α} {i : Fin d}
    (h : ascriptionSlot ts d a = some i) :
    ascriptionSlot ts (d+1) a = some i.succ := by
  obtain ⟨j, hj, result⟩ := Option.bind_eq_some_iff.mp h
  by_cases fit : ts.length ≤ d
  · have bigger : ts.length ≤ d + 1 := by omega
    simp only [dite_eq_left fit, pure, Option.some.injEq] at result
    simp only [ascriptionSlot, hj, bind, Option.bind_some, dite_eq_left bigger, pure, Option.some.injEq]
    rw [← result]
    apply Fin.ext
    simp only [Fin.val_succ]
    omega
  · simp [fit] at result

private theorem linked_var {F : Fragment} {l : Linked F n d} {i} (h : forget l = .var i) : l = .var i := by
  cases l <;> simp only [forget, reduceCtorEq] at h
  cases h
  rfl

theorem ascribed_iff {F : Fragment} (Γ : Ctx n d) (i : Fin d) (u : Inference.Expr F d)
    (a b : Ty n) (typed : Γ i = .arr a a) :
    (∃ l, forget l = .app (.var i) u ∧ HasType F Γ l b) ↔
      b = a ∧ ∃ l, forget l = u ∧ HasType F Γ l a := by
  constructor
  · rintro ⟨_, eq, ht⟩
    cases ht <;> simp only [forget, reduceCtorEq] at eq
    rename_i hx hf
    obtain ⟨h, h'⟩ := Expr.app.inj eq
    rw [linked_var h] at hf
    obtain ⟨rfl, rfl⟩ := Ty.arr.inj ((hf.unique (.var i)).trans typed)
    exact ⟨rfl, _, h', hx⟩
  · rintro ⟨rfl, l, h, ty⟩
    exact ⟨.app (.var i) l, congrArg (Expr.app (.var i)) h, .app (typed ▸ .var i) ty⟩
end Silmaril.Logic.Lem.Elaboration.Proofs
