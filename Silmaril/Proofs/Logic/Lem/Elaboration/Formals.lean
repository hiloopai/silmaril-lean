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

end Silmaril.Logic.Lem.Elaboration.Proofs
