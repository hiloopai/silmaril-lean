module

public import Silmaril.Semantics.SparcTso.Litmus.Defs
public import Silmaril.Proofs.Semantics.SparcTso.Litmus.Shape
public import Silmaril.Proofs.Semantics.SparcTso.Litmus.Unfold
public import Silmaril.Proofs.Semantics.SparcTso.Litmus.Tests
public import Silmaril.Proofs.Semantics.SparcTso.Litmus.Cycle

/-!
# Proofs: the Dekker program under the printed clauses

Every TSO pomset of a Dekker thread `a := 1; if b = 0 then c := 1 else skip` only
writes `a` and `c` with the value `1`, and if it writes `c` then its global write
`a := 1` precedes its read `b = 0` (the test flushes the buffer before reading,
`rel_pt_flush`). The two threads then form the store-buffering cycle of
`par_cycle`, so no execution of the Dekker program ends with `z = 1` and `w = 1`
from a state with `z = w = 0`.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Litmus

open Silmaril.Semantics Silmaril.Semantics.SparcTso Pomset BState Footstep
open ExecutionExamples
open Silmaril.Proofs.Semantics.SparcTso.Execution

namespace DekkerProgram

open L4

/-- The labels of a thread that writes only `a` and `c`, always with `1`. -/
def Inv (a c : L4) (l : Act L4 ℕ) : Prop :=
  ∀ q v, (l = .write q v ∨ l = .bufWrite q v) → (q = a ∨ q = c) ∧ v = 1

theorem inv_pomset {a c : L4} {Lb : Buf L4 ℕ} (h : ∀ p ∈ Lb, (p.1 = a ∨ p.1 = c) ∧ p.2 = 1) :
    Only (Buf.pomset Lb) (Inv a c) :=
  only_pomset fun q v hm q' u hl => by
    rcases hl with hl | hl <;> cases hl
    exact h _ hm

theorem inv_skip {a c : L4} : Inv a c .skip := fun _ _ h => by rcases h with h | h <;> cases h

theorem inv_read {a c q : L4} {v : ℕ} : Inv a c (.read q v) := fun _ _ h => by
  rcases h with h | h <;> cases h

theorem inv_bw {a c q : L4} (hy : q = a ∨ q = c) : Inv a c (.bufWrite q 1) := fun _ _ h => by
  rcases h with h | h <;> cases h
  exact ⟨hy, rfl⟩

theorem inv_weaken {a c : L4} {P : TPomset L4 ℕ} (h : Only P (Inv a a)) : Only P (Inv a c) :=
  fun e q v hl => ⟨Or.inl ((h e q v hl).1.elim id id), (h e q v hl).2⟩

/-- Finiteness of the composite pomsets built below. -/
local macro "fin_tac" : tactic => `(tactic| repeat' (first
  | apply finite_seq | apply finite_par | apply finite_single | apply finite_pomset))

/-- Reduce `Only` of a composite pomset to its buffers. -/
local macro "only_tac" : tactic => `(tactic|
  repeat'
    first
    | apply only_seq
    | apply only_par
    | exact only_single inv_skip
    | exact only_single inv_read
    | exact only_single (inv_bw (Or.inl rfl))
    | exact only_single (inv_bw (Or.inr rfl))
    | apply inv_pomset)

theorem thread_facts (a b c : L4) (hac : a ≠ c) {P : TPomset L4 ℕ} {L' : Buf L4 ℕ}
    (h : (P, L') ∈ (dekkerThread a b c).pt []) :
    Finite P.E ∧ Lbl P (.bufWrite a 1) ∧ Only P (Inv a c) ∧
      (Lbl P (.write c 1) → Before P (.write a 1) (.read b 0)) := by
  obtain ⟨L₁, L₂, P₁, La, P₂, L₃, L₄, hL, h₁, h₂, hL₃, rfl⟩ := seq_pt h
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hL.symm
  obtain ⟨M₁, M₂, Pe, v, L'', M₄, hM, he, hM', rfl⟩ := assign_pt h₁
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hM.symm
  obtain ⟨rfl, N₁, N₄, hN, rfl⟩ := val_pt he
  obtain ⟨rfl, hN'⟩ := List.append_eq_nil_iff.1 hN.symm
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hN'
  obtain ⟨K₁, K₂, T, Lt, C, K₃, K₄, t, hK, hT, hC, hK₃, rfl⟩ := ite_pt h₂
  obtain ⟨rfl, J₁, J₂, Py, P0, vy, v0, hJ, hPy, hP0, ht, rfl⟩ := rel_pt_flush hT
  obtain ⟨rfl, Q₁, Q₄, hQ, rfl⟩ := val_pt hP0
  obtain ⟨rfl, hQ'⟩ := List.append_eq_nil_iff.1 hQ.symm
  obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.1 hQ'
  obtain ⟨Y₁, Y₄, hY, rfl⟩ := var_pt hPy
  obtain ⟨rfl, hY'⟩ := List.append_eq_nil_iff.1 hY.symm
  obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.1 hY'
  -- the buffer of `a := 1`
  have hA : ∀ p, p ∈ M₄ ∨ p ∈ K₁ ∨ p ∈ J₁ ∨ p ∈ J₂ → p = (a, 1) := by
    intro p hp
    have : p ∈ M₄ ++ La := by
      subst hK hJ; simp only [List.mem_append]; tauto
    rw [← hM'] at this; simpa using this
  have hbw : Lbl (seq (seq (Buf.pomset []) (seq (seq (seq (Buf.pomset []) (single .skip))
      (Buf.pomset [])) (single (.bufWrite a 1)))) (Buf.pomset M₄)) (.bufWrite a 1) :=
    lbl_seq_left (lbl_seq_right (finite_pomset _) (lbl_seq_right (by fin_tac)
      (lbl_single_self _)))
  cases t with
  | false =>
    obtain ⟨R₁, R₄, hR, rfl⟩ := skip_pt hC
    obtain ⟨rfl, hR'⟩ := List.append_eq_nil_iff.1 hR.symm
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hR'
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hK₃.symm
    obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.1 hL₃.symm
    have honly : Only (seq (seq (Buf.pomset []) (seq
        (seq (seq (Buf.pomset []) (seq (seq (seq (Buf.pomset []) (single .skip)) (Buf.pomset []))
          (single (.bufWrite a 1)))) (Buf.pomset M₄))
        (seq (seq (Buf.pomset K₁) (seq (seq (seq (Buf.pomset J₁) (seq (Buf.pomset J₂)
          (par (seq (seq (Buf.pomset []) (single (.read b vy))) (Buf.pomset []))
            (seq (seq (Buf.pomset []) (single .skip)) (Buf.pomset []))))) (Buf.pomset []))
          (seq (seq (Buf.pomset []) (single .skip)) (Buf.pomset [])))) (Buf.pomset []))))
        (Buf.pomset [])) (Inv a a) := by
      only_tac
      all_goals intro p hp
      all_goals first
        | (simp at hp)
        | (rw [hA p (by tauto)]; simp)
    refine ⟨by fin_tac, lbl_seq_left (lbl_seq_right (finite_pomset _) (lbl_seq_left hbw)),
      inv_weaken honly, fun ⟨e, he⟩ => absurd ((honly e c 1 (Or.inl he)).1.elim
        (fun h => h.symm) (fun h => h.symm)) hac⟩
  | true =>
    have hvy : vy = 0 := by simpa [natEq] using ht.symm
    subst hvy
    obtain ⟨R₁, R₂, Pe', v', L₅, R₄, hR, he', hR', rfl⟩ := assign_pt hC
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hR.symm
    obtain ⟨rfl, S₁, S₄, hS, rfl⟩ := val_pt he'
    obtain ⟨rfl, hS'⟩ := List.append_eq_nil_iff.1 hS.symm
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hS'
    have hCc : ∀ p, p ∈ R₄ ∨ p ∈ K₄ ∨ p ∈ L₄ → p = (c, 1) := by
      intro p hp
      have : p ∈ R₄ ++ K₃ := by
        subst hK₃ hL₃; simp only [List.mem_append]; tauto
      rw [← hR'] at this; simpa using this
    refine ⟨by fin_tac, lbl_seq_left (lbl_seq_right (finite_pomset _) (lbl_seq_left hbw)),
      ?_, fun _ => ?_⟩
    · only_tac
      all_goals intro p hp
      all_goals first
        | (simp at hp)
        | (rw [hA p (by tauto)]; simp)
        | (rw [hCc p (by tauto)]; simp)
    · -- the read `b = 0` lies in the test, after the flush of `a := 1`
      have hread : Lbl (seq (seq (Buf.pomset J₁) (seq (Buf.pomset J₂)
          (par (seq (seq (Buf.pomset []) (single (.read b 0))) (Buf.pomset []))
            (seq (seq (Buf.pomset []) (single .skip)) (Buf.pomset []))))) (Buf.pomset []))
          (.read b 0) :=
        lbl_seq_left (lbl_seq_right (finite_pomset _) (lbl_seq_right (finite_pomset _)
          (lbl_par_left (lbl_seq_left (lbl_seq_right (finite_pomset _) (lbl_single_self _))))))
      have hmem : (a, 1) ∈ M₄ ++ (K₁ ++ (J₁ ++ J₂)) := by
        rw [← hJ, ← hK, ← hM']; simp
      apply before_seq_left
      apply before_seq_right (finite_pomset _)
      simp only [List.mem_append] at hmem
      rcases hmem with h | h | h | h
      · exact before_seq (by fin_tac) (lbl_seq_right (by fin_tac) (lbl_pomset_of_mem h))
          (lbl_seq_left (lbl_seq_right (finite_pomset _) (lbl_seq_left hread)))
      · exact before_seq_right (by fin_tac) (before_seq_left (before_seq (finite_pomset _)
          (lbl_pomset_of_mem h) (lbl_seq_left hread)))
      · refine before_seq_right (by fin_tac) (before_seq_left (before_seq_right
          (finite_pomset _) (before_seq_left (before_seq_left (before_seq (finite_pomset _)
            (lbl_pomset_of_mem h) ?_)))))
        exact lbl_seq_right (finite_pomset _)
          (lbl_par_left (lbl_seq_left (lbl_seq_right (finite_pomset _) (lbl_single_self _))))
      · refine before_seq_right (by fin_tac) (before_seq_left (before_seq_right
          (finite_pomset _) (before_seq_left (before_seq_left (before_seq_right
            (finite_pomset _) (before_seq (finite_pomset _) (lbl_pomset_of_mem h) ?_))))))
        exact lbl_par_left (lbl_seq_left (lbl_seq_right (finite_pomset _) (lbl_single_self _)))

/-- A thread's global write of value `1` to `c`, if the final state holds `c : 1`
from an initial `c : 0`. -/
theorem final_write {P₁ P₂ : TPomset L4 ℕ} {σ σ' : BState L4 ℕ} {c : L4}
    (hE : (σ, σ') ∈ Exec (Pomset.par P₁ P₂)) (h0 : σ (.glob c) = some 0)
    (h1 : σ' (.glob c) = some 1) : ∃ e, (Pomset.par P₁ P₂).label e = .write c 1 := by
  obtain ⟨-, Λ, hΛ, s, ⟨hs, -, -⟩, -, hσ'⟩ := hE
  have hτ := FP.final_glob hs c
  simp only at hσ'
  rw [hσ', Footprint.upd_apply, h0] at h1
  have ht : s.2 (.glob c) = some 1 := by
    cases h : s.2 (.glob c) with
    | none => rw [h] at h1; cases h1
    | some u => rw [h] at h1; exact h1
  rw [hτ, lin_eq_map hΛ] at ht
  obtain ⟨e, -, he⟩ := mem_globalWrites (lastWrite_mem ht)
  exact ⟨e, he⟩

/-- Under the printed clauses, no execution of the Dekker program from a state with
`z = w = 0` ends with `z = 1` and `w = 1`. -/
theorem no_violation {σ σ' : BState L4 ℕ} (hz : σ (.glob .z) = some 0)
    (hw : σ (.glob .w) = some 0) (h : (σ, σ') ∈ dekker.exec) :
    ¬ (σ' (.glob .z) = some 1 ∧ σ' (.glob .w) = some 1) := by
  rintro ⟨hz', hw'⟩
  obtain ⟨P, hP, hE⟩ := h
  obtain ⟨L₁, L₂, P₁, P₂, hL, -, h₁, h₂, rfl⟩ := par_pt hP
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hL.symm
  obtain ⟨-, ⟨b₁, hb₁⟩, i₁, o₁⟩ := thread_facts .x .y .z (by decide) h₁
  obtain ⟨-, ⟨b₂, hb₂⟩, i₂, o₂⟩ := thread_facts .y .x .w (by decide) h₂
  have : Nonempty P₁.E := ⟨b₁⟩
  have : Nonempty P₂.E := ⟨b₂⟩
  have e := (flushNothing (seq (Buf.pomset []) (Pomset.par P₁ P₂))).trans
    ((seqCongr Buf.pomsetNil (Iso.refl _)).trans (emptySeq _))
  rw [exec_iso e] at hE
  -- which thread wrote `z`, and which wrote `w`
  obtain ⟨ez, hez⟩ := final_write hE hz hz'
  obtain ⟨ew, hew⟩ := final_write hE hw hw'
  have hzP₁ : Lbl P₁ (.write .z 1) := by
    rcases ez with a | b
    · exact ⟨a, hez⟩
    · have := (i₂ b .z 1 (Or.inl hez)).1; simp at this
  have hwP₂ : Lbl P₂ (.write .w 1) := by
    rcases ew with a | b
    · have := (i₁ a .w 1 (Or.inl hew)).1; simp at this
    · exact ⟨b, hew⟩
  obtain ⟨wx, ry, hwx, hry, hxy⟩ := o₁ hzP₁
  obtain ⟨wy, rx, hwy, hrx, hyx⟩ := o₂ hwP₂
  refine par_cycle (x := .x) (y := .y) ⟨1, hwx⟩ hry ⟨1, hwy⟩ hrx hxy hyx ?_ ?_ ?_ ?_ hE
  · intro e v
    constructor <;> intro h
    · have := (i₁ e .y v (Or.inl h)).1; simp at this
    · have := (i₁ e .y v (Or.inr h)).1; simp at this
  · intro e v
    constructor <;> intro h
    · have := (i₂ e .x v (Or.inl h)).1; simp at this
    · have := (i₂ e .x v (Or.inr h)).1; simp at this
  · intro e v h; rw [(i₁ e .x v (Or.inl h)).2]; decide
  · intro e v h; rw [(i₂ e .y v (Or.inl h)).2]; decide

end DekkerProgram

end Silmaril.Proofs.Semantics.SparcTso.Litmus
