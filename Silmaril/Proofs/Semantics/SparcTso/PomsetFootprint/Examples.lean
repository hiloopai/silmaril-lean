module

public import Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint.Basic
public import Mathlib.Tactic.FinCases

/-!
# Proofs: footprint regressions

* The linear pomset `x̄:=1 → x:=1` (a buffered write and its flush) under
  `Λ = [x̄:=1, x:=1]`, by `Seq` and `Act`: it has the footstep
  `([x:0, x̄:v₀], [x:1, x̄:v₀])`.
* `δ ∥ δ` under `Λ = [δ, δ]`, by `Par`: it has the footstep `([ ], [ ])`. Under the
  paper's literal `Par` rule, which keeps the other component's `δ`, no `Λᵢ` would
  lie in `Γ(Pᵢ)`.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint

open Silmaril.Semantics Silmaril.Semantics.SparcTso Pomset BState Footstep
open PomsetFootprintExamples

theorem bstate_ext_unit' {σ τ : BState Unit ℕ}
    (hg : σ (.glob ()) = τ (.glob ())) (hb : σ (.buf ()) = τ (.buf ())) : σ = τ := by
  funext l; cases l <;> assumption

theorem flush_gamma : Gamma flushPomset [.inl (0 : Fin 2), .inl (1 : Fin 2)] := by
  refine ⟨fun e => ?_, fun i j a b hi hj hab => ?_⟩
  · fin_cases e
    · exact ⟨⟨0, by simp⟩, rfl, fun j hj => by
        fin_cases j <;> simp_all⟩
    · exact ⟨⟨1, by simp⟩, rfl, fun j hj => by
        fin_cases j <;> simp_all⟩
  · change a.val < b.val at hab
    fin_cases i <;> fin_cases j <;> simp at hi hj <;> subst hi hj <;> simp_all

theorem single_mem {P : Pomset.{0} (Act Unit ℕ)} (e : P.E) (he : ∀ e', e' = e)
    {s : Footstep Unit ℕ} (hs : s ∈ (P.label e).footprint) :
    FP P [.inl e] s :=
  (single_iff e he _ s).2 ⟨[], [], rfl, by
    change s ∈ seqFp (seqFp unitFp _) unitFp
    rwa [seqFp_unitFp, unitFp_seqFp]⟩

theorem flush_mem :
    FP flushPomset [.inl (0 : Fin 2), .inl (1 : Fin 2)]
      (union (gl () 0) (bf () .zero), union (gl () 1) (bf () .zero)) := by
  let D : Fin 2 → Prop := fun i => i.val = 0
  let s₁ : Footstep Unit ℕ := (bf () (.mk 0 0), bf () (.mk 1 1))
  let s₂ : Footstep Unit ℕ :=
    (union (gl () 0) (bf () (.mk 1 1)), union (gl () 1) (bf () (.mk 1 0)))
  have key : ((union (gl () 0) (bf () .zero), union (gl () 1) (bf () .zero)) :
      Footstep Unit ℕ) = s₁.seq s₂ := by
    refine Prod.ext (bstate_ext_unit' ?_ ?_) (bstate_ext_unit' ?_ ?_) <;>
      simp [s₁, s₂, Footstep.seq, BState.union, BState.sdiff, BState.upd, gl, bf, BEntry.mk]
  rw [key]
  have h₁ : FP (flushPomset.induced D) [.inl ⟨(0 : Fin 2), rfl⟩] s₁ :=
    single_mem (P := flushPomset.induced D) ⟨(0 : Fin 2), rfl⟩
      (fun e => Subtype.ext (Fin.ext e.2)) ⟨0, 0, rfl⟩
  have h₂ : FP (flushPomset.induced fun e => ¬ D e) [.inl ⟨(1 : Fin 2), by simp [D]⟩] s₂ :=
    single_mem (P := flushPomset.induced fun e => ¬ D e) ⟨(1 : Fin 2), by simp [D]⟩
      (fun e => by
        obtain ⟨⟨k, hk⟩, he⟩ := e
        simp only [D] at he
        apply Subtype.ext; apply Fin.ext; change k = 1; omega)
      ⟨0, 1, 0, rfl⟩
  have ok : SeqOk s₁ s₂ := by
    intro l a b ha hb
    cases l <;> simp_all [s₁, s₂, BState.union, BState.sdiff, BState.upd, gl, bf, BEntry.mk]
  exact FP.seq flushPomset D (fun a b ha hb => by
      change a.val < b.val; simp only [D] at ha hb; omega) _ _ s₁ s₂ h₁ h₂ ok

theorem skipPar_mem : FP skipPar [.inl false, .inl true] (empty, empty) := by
  let D : Bool → Prop := fun e => e = false
  have h₁ : FP (skipPar.induced D) [.inl ⟨false, rfl⟩] (empty, empty) :=
    single_mem (P := skipPar.induced D) ⟨false, rfl⟩
      (fun e => Subtype.ext e.2) rfl
  have h₂ : FP (skipPar.induced fun e => ¬ D e) [.inl ⟨true, by simp [D]⟩] (empty, empty) :=
    single_mem (P := skipPar.induced fun e => ¬ D e) ⟨true, by simp [D]⟩
      (fun e => Subtype.ext (by obtain ⟨e, he⟩ := e; simpa [D] using he)) rfl
  have z : Zeta (empty : BState Unit ℕ) := fun _ _ h => by simp [BState.empty] at h
  have c : Compat (empty : BState Unit ℕ) empty := fun _ _ _ h => by simp [BState.empty] at h
  have := FP.par skipPar D (fun _ _ _ _ => ⟨id, id⟩)
    [.inl false, .inl true] (empty, empty) (empty, empty)
    (by simpa [Slot.parProj, D] using h₁)
    (by simpa [Slot.parProj, D] using h₂) z z z z c c
  have e : (union BState.empty BState.empty : BState Unit ℕ) = BState.empty := funext fun _ => rfl
  rwa [e] at this

end Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint
