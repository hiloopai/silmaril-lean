module

public import Silmaril.Semantics.SparcTso.Buffered.Thms

/-!
# Proofs: unfolding `P_T` for the clauses of the litmus programs

Each lemma unfolds `P_T = split ⊳ P_B ⊳ split` for one syntactic form.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Litmus

open Silmaril.Semantics Silmaril.Semantics.SparcTso Pomset

universe v w

variable {Loc : Type v} {Val : Type w} [DecidableEq Loc]

theorem val_pt {n v : Val} {L L' : Buf Loc Val} {P : TPomset Loc Val}
    (h : (P, v, L') ∈ (VExp.val n : VExp Loc Val).pt L) :
    v = n ∧ ∃ L₁ L₄, L = L₁ ++ (L₄ ++ L') ∧
      P = seq (seq (Buf.pomset L₁) (single .skip)) (Buf.pomset L₄) := by
  obtain ⟨L₁, L₂, Q, L₃, L₄, rfl, hQ, rfl, rfl⟩ := mem_flushAround.1 h
  have hq : (Q, v, L₄ ++ L') = (single .skip, n, L₂) := hQ
  simp only [Prod.mk.injEq] at hq
  obtain ⟨h1, h2, h3⟩ := hq
  subst h1 h2 h3
  exact ⟨rfl, L₁, L₄, rfl, rfl⟩

theorem var_pt {y : Loc} {v : Val} {L L' : Buf Loc Val} {P : TPomset Loc Val}
    (h : (P, v, L') ∈ (VExp.var y : VExp Loc Val).pt L) :
    ∃ L₁ L₄, L = L₁ ++ (L₄ ++ L') ∧
      P = seq (seq (Buf.pomset L₁) (single (.read y v))) (Buf.pomset L₄) := by
  obtain ⟨L₁, L₂, Q, L₃, L₄, rfl, hQ, rfl, rfl⟩ := mem_flushAround.1 h
  obtain ⟨v', -, hq⟩ := hQ
  simp only [Prod.mk.injEq] at hq
  obtain ⟨h1, h2, h3⟩ := hq
  subst h1 h2 h3
  exact ⟨L₁, L₄, rfl, rfl⟩

theorem assign_pt {x : Loc} {e : VExp Loc Val} {L L' : Buf Loc Val} {P : TPomset Loc Val}
    (h : (P, L') ∈ (Cmd.assign x e).pt L) :
    ∃ L₁ L₂ Pe v L'' L₄, L = L₁ ++ L₂ ∧ (Pe, v, L'') ∈ e.pt L₂ ∧
      L'' ++ [(x, v)] = L₄ ++ L' ∧
      P = seq (seq (Buf.pomset L₁) (seq Pe (single (.bufWrite x v)))) (Buf.pomset L₄) := by
  obtain ⟨L₁, L₂, Q, L₃, L₄, rfl, hQ, rfl, rfl⟩ := mem_flushAroundCmd.1 h
  obtain ⟨Pe, v, L'', he, hq⟩ := hQ
  simp only [Prod.mk.injEq] at hq
  obtain ⟨rfl, h3⟩ := hq
  exact ⟨L₁, L₂, Pe, v, L'', L₄, rfl, he, h3.symm, rfl⟩

theorem skip_pt {L L' : Buf Loc Val} {P : TPomset Loc Val} (h : (P, L') ∈ (Cmd.skip).pt L) :
    ∃ L₁ L₄, L = L₁ ++ (L₄ ++ L') ∧
      P = seq (seq (Buf.pomset L₁) (single .skip)) (Buf.pomset L₄) := by
  obtain ⟨L₁, L₂, Q, L₃, L₄, rfl, hQ, rfl, rfl⟩ := mem_flushAroundCmd.1 h
  have hq : (Q, L₄ ++ L') = (single .skip, L₂) := hQ
  simp only [Prod.mk.injEq] at hq
  obtain ⟨h1, h3⟩ := hq
  subst h1 h3
  exact ⟨L₁, L₄, rfl, rfl⟩

theorem seq_pt {c₁ c₂ : Cmd Loc Val} {L L' : Buf Loc Val} {P : TPomset Loc Val}
    (h : (P, L') ∈ (Cmd.seq c₁ c₂).pt L) :
    ∃ L₁ L₂ P₁ La P₂ L₃ L₄, L = L₁ ++ L₂ ∧ (P₁, La) ∈ c₁.pt L₂ ∧ (P₂, L₃) ∈ c₂.pt La ∧
      L₃ = L₄ ++ L' ∧ P = seq (seq (Buf.pomset L₁) (seq P₁ P₂)) (Buf.pomset L₄) := by
  obtain ⟨L₁, L₂, Q, L₃, L₄, rfl, hQ, rfl, rfl⟩ := mem_flushAroundCmd.1 h
  obtain ⟨P₁, La, P₂, b, h₁, h₂, hq⟩ := hQ
  simp only [Prod.mk.injEq] at hq
  obtain ⟨rfl, rfl⟩ := hq
  exact ⟨L₁, L₂, P₁, La, P₂, _, L₄, rfl, h₁, h₂, rfl, rfl⟩

theorem ite_pt {b : BExp Loc Val} {c₁ c₂ : Cmd Loc Val} {L L' : Buf Loc Val}
    {P : TPomset Loc Val} (h : (P, L') ∈ (Cmd.ite b c₁ c₂).pt L) :
    ∃ (L₁ L₂ : Buf Loc Val) (T : TPomset Loc Val) (Lt : Buf Loc Val) (C : TPomset Loc Val)
      (L₃ L₄ : Buf Loc Val) (t : Bool), L = L₁ ++ L₂ ∧ (T, t, Lt) ∈ b.pt L₂ ∧
      (C, L₃) ∈ (if t then c₁ else c₂).pt Lt ∧ L₃ = L₄ ++ L' ∧
      P = seq (seq (Buf.pomset L₁) (seq T C)) (Buf.pomset L₄) := by
  obtain ⟨L₁, L₂, Q, L₃, L₄, rfl, hQ, rfl, rfl⟩ := mem_flushAroundCmd.1 h
  rcases hQ with ⟨T, Lt, C, b', hT, hC, hq⟩ | ⟨T, Lt, C, b', hT, hC, hq⟩ <;>
    simp only [Prod.mk.injEq] at hq <;> obtain ⟨rfl, rfl⟩ := hq
  · exact ⟨L₁, L₂, T, Lt, C, _, L₄, true, rfl, hT, hC, rfl, rfl⟩
  · exact ⟨L₁, L₂, T, Lt, C, _, L₄, false, rfl, hT, hC, rfl, rfl⟩

theorem par_pt {c₁ c₂ : Cmd Loc Val} {L L' : Buf Loc Val} {P : TPomset Loc Val}
    (h : (P, L') ∈ (Cmd.par c₁ c₂).pt L) :
    ∃ L₁ L₂ P₁ P₂, L = L₁ ++ L₂ ∧ L' = [] ∧ (P₁, []) ∈ c₁.pt [] ∧ (P₂, []) ∈ c₂.pt [] ∧
      P = seq (seq (Buf.pomset L₁) (seq (Buf.pomset L₂) (par P₁ P₂))) (Buf.pomset []) := by
  obtain ⟨L₁, L₂, Q, L₃, L₄, rfl, hQ, h3, rfl⟩ := mem_flushAroundCmd.1 h
  obtain ⟨P₁, P₂, h₁, h₂, hq⟩ := hQ
  simp only [Prod.mk.injEq] at hq
  obtain ⟨rfl, rfl⟩ := hq
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h3.symm
  exact ⟨L₁, L₂, P₁, P₂, rfl, rfl, h₁, h₂, rfl⟩

end Silmaril.Proofs.Semantics.SparcTso.Litmus
