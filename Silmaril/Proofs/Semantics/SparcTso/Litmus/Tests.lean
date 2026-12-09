module

public import Silmaril.Semantics.SparcTso.Buffered.Thms

/-!
# Proofs: relational tests flush the buffer

`P_B_L(e₁ ⊙ e₂)` is the fork/join clause, so the TSO pomsets of a relational
test `e₁ ⊙ e₂` from a buffer `L` flush all of `L` before evaluating `e₁ ∥ e₂`, and
end with an empty buffer.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Litmus

open Silmaril.Semantics Silmaril.Semantics.SparcTso Pomset

universe v w

variable {Loc : Type v} {Val : Type w} [DecidableEq Loc]

theorem rel_pt_flush {r : Val → Val → Bool} {e₁ e₂ : VExp Loc Val} {L L' : Buf Loc Val}
    {P : TPomset Loc Val} {t : Bool} (h : (P, t, L') ∈ (BExp.rel r e₁ e₂).pt L) :
    L' = [] ∧ ∃ L₁ L₂ P₁ P₂ v₁ v₂, L = L₁ ++ L₂ ∧ (P₁, v₁, []) ∈ e₁.pt [] ∧
      (P₂, v₂, []) ∈ e₂.pt [] ∧ t = r v₁ v₂ ∧
      P = seq (seq (Buf.pomset L₁) (seq (Buf.pomset L₂) (par P₁ P₂))) (Buf.pomset []) := by
  obtain ⟨L₁, L₂, Q, L₃, L₄, hL, hQ, hL₃, rfl⟩ := mem_flushAround.1 h
  obtain ⟨P₁, v₁, P₂, v₂, h₁, h₂, hq⟩ := hQ
  simp only [Prod.mk.injEq] at hq
  obtain ⟨rfl, rfl, rfl⟩ := hq
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hL₃.symm
  exact ⟨rfl, L₁, L₂, P₁, P₂, v₁, v₂, hL, h₁, h₂, rfl, rfl⟩

end Silmaril.Proofs.Semantics.SparcTso.Litmus
