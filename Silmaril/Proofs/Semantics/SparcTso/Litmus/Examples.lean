module

public import Silmaril.Semantics.SparcTso.Litmus.Defs
public import Silmaril.Proofs.Semantics.SparcTso.Execution.Examples

/-!
# Proofs: a Peterson-shaped execution from the intended initial state
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Litmus

open Silmaril.Semantics Silmaril.Semantics.SparcTso Pomset BState Footstep
open Silmaril.Proofs.Semantics.SparcTso.Footprint Silmaril.Proofs.Semantics.SparcTso.Execution
open Silmaril.Proofs.Semantics.SparcTso.Execution.Dekker ExecutionExamples L4

local macro "l4" : tactic => `(tactic| first
  | (apply compat_l4; simp [OC, Footstep.seq, gl, bf, BState.empty])
  | (apply ext_l4; simp [Footstep.seq, gl, bf, BState.empty, xAt])
  | (apply zeta_l4; intro a e h; cases a <;> simp [Footstep.seq, gl, bf, BState.empty] at h <;>
    exact h.symm))

local macro "mem_tac" : tactic =>
  `(tactic| (
    simp only [List.map_cons, List.map_nil]
    first
      | exact List.mem_cons_self
      | exact List.mem_cons_of_mem _ List.mem_cons_self
      | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          List.mem_cons_self))
      | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))))

/-- `([x̄:v₀], [x̄:v₁]) ∈ ⟦x̄:=v⟧`. -/
abbrev bwv (v : ℕ) : Footstep L4 ℕ := (bf .x .zero, bf .x (.succ v 0))
/-- `([x:p, x̄:v₁], [x:v, x̄:v₀]) ∈ ⟦x:=v⟧`. -/
abbrev wrv (p v : ℕ) : Footstep L4 ℕ :=
  (union (gl .x p) (bf .x (.succ v 0)), union (gl .x v) (bf .x .zero))
/-- `([x:v, x̄:v₀], [ ]) ∈ ⟦x=v⟧`. -/
abbrev rdv (v : ℕ) : Footstep L4 ℕ := (union (gl .x v) (bf .x .zero), BState.empty)
/-- `([x:p], [x:v]) ∈ ⟦x:=v⟧*`. -/
abbrev evv (p v : ℕ) : Footstep L4 ℕ := (gl .x p, gl .x v)

/-- First thread under `[x̄:=1, x:=1, x:=2, x=2, δ, δ]`. -/
abbrev pF : Footstep L4 ℕ :=
  u.seq (((bwv 1).seq u).seq (((wrv 0 1).seq ((evv 1 2).seq u)).seq (((rdv 2).seq u).seq
    ((u.seq u).seq ((u.seq u).seq u)))))

/-- Second thread under `[x:=1, x̄:=2, x:=2, x=2, δ, δ]`. -/
abbrev pT : Footstep L4 ℕ :=
  ((evv 0 1).seq u).seq (((bwv 2).seq u).seq (((wrv 1 2).seq u).seq (((rdv 2).seq u).seq
    ((u.seq u).seq ((u.seq u).seq u)))))

theorem pF_mem : pF ∈ seqFp (envFp []) (chainFp [(.bufWrite .x 1, []), (.write .x 1, [(.x, 2)]),
    (.read .x 2, []), (.skip, []), (.skip, [])]) := by
  refine mem_seqFp u_mem (mem_seqFp (mem_seqFp ⟨0, 0, rfl⟩ u_mem ?_) (mem_seqFp
    (mem_seqFp ⟨0, 1, 0, rfl⟩ (mem_seqFp ⟨1, rfl⟩ u_mem ?_) ?_) (mem_seqFp
      (mem_seqFp (Or.inl rfl) u_mem ?_) (mem_seqFp (mem_seqFp u_mem u_mem ?_)
        (mem_seqFp (mem_seqFp u_mem u_mem ?_) u_mem ?_) ?_) ?_) ?_) ?_) ?_ <;> l4

theorem pT_mem : pT ∈ seqFp (envFp [(.x, 1)]) (chainFp [(.bufWrite .x 2, []),
    (.write .x 2, []), (.read .x 2, []), (.skip, []), (.skip, [])]) := by
  refine mem_seqFp (mem_seqFp ⟨0, rfl⟩ u_mem ?_) (mem_seqFp (mem_seqFp ⟨0, 0, rfl⟩ u_mem ?_)
    (mem_seqFp (mem_seqFp ⟨1, 2, 0, rfl⟩ u_mem ?_) (mem_seqFp
      (mem_seqFp (Or.inl rfl) u_mem ?_) (mem_seqFp (mem_seqFp u_mem u_mem ?_)
        (mem_seqFp (mem_seqFp u_mem u_mem ?_) u_mem ?_) ?_) ?_) ?_) ?_) ?_ <;> l4

/-- Events of the first thread. -/
abbrev PF : petersonOk.E → Prop := fun e => e.1 = false

/-- Events of the second thread. -/
abbrev PT : petersonOk.E → Prop := fun e => ¬ PF e

theorem petersonOk_lin : Lin petersonOk petersonOkΛ := by
  refine lin_of_pairwise _ (by decide) (fun e => ?_) ?_
  · obtain ⟨t, i⟩ := e
    cases t <;> fin_cases i <;> simp
  · simp

theorem petersonOk_fp : FP petersonOk petersonOkΛ (xAt 0, xAt 2) := by
  have hF : FP (petersonOk.induced PF) (petersonOkΛ.filterMap (Slot.parProj PF)) pF := by
    have := chain_mem (P := petersonOk.induced PF)
      [(⟨(false, 0), rfl⟩, []), (⟨(false, 1), rfl⟩, [(.x, 2)]), (⟨(false, 2), rfl⟩, []),
        (⟨(false, 3), rfl⟩, []), (⟨(false, 4), rfl⟩, [])]
      (by simp) (by simp [Pomset.induced]) (fun e => by
        obtain ⟨⟨t, i⟩, h⟩ := e
        cases h; fin_cases i <;> mem_tac) [] pF pF_mem
    convert this using 2
    simp only [petersonOkΛ, List.map_cons, List.map_nil]
    rw [fm_pos (D := PF) (e := (false, 0)) rfl, fm_pos (D := PF) (e := (false, 1)) rfl,
      fm_none (D := PF) (e := (true, 0)) (by decide) (by intro _ _ h; cases h),
      fm_write (D := PF) (e := (true, 1)) (by decide) rfl,
      fm_pos (D := PF) (e := (false, 2)) rfl,
      fm_none (D := PF) (e := (true, 2)) (by decide) (by intro _ _ h; cases h),
      fm_pos (D := PF) (e := (false, 3)) rfl, fm_pos (D := PF) (e := (false, 4)) rfl,
      fm_none (D := PF) (e := (true, 3)) (by decide) (by intro _ _ h; cases h),
      fm_none (D := PF) (e := (true, 4)) (by decide) (by intro _ _ h; cases h)]
    rfl
  have hT : FP (petersonOk.induced PT) (petersonOkΛ.filterMap (Slot.parProj PT)) pT := by
    have := chain_mem (P := petersonOk.induced PT)
      [(⟨(true, 0), nofun⟩, []), (⟨(true, 1), nofun⟩, []), (⟨(true, 2), nofun⟩, []),
        (⟨(true, 3), nofun⟩, []), (⟨(true, 4), nofun⟩, [])]
      (by simp) (by simp [Pomset.induced]) (fun e => by
        obtain ⟨⟨t, i⟩, h⟩ := e
        cases t
        · exact absurd rfl h
        · fin_cases i <;> mem_tac) [(.x, 1)] pT pT_mem
    convert this using 2
    simp only [petersonOkΛ, List.map_cons, List.map_nil]
    rw [fm_none (D := PT) (e := (false, 0)) (· rfl) (by intro _ _ h; cases h),
      fm_write (D := PT) (e := (false, 1)) (· rfl) rfl,
      fm_pos (D := PT) (e := (true, 0)) (by decide), fm_pos (D := PT) (e := (true, 1)) (by decide),
      fm_none (D := PT) (e := (false, 2)) (· rfl) (by intro _ _ h; cases h),
      fm_pos (D := PT) (e := (true, 2)) (by decide),
      fm_none (D := PT) (e := (false, 3)) (· rfl) (by intro _ _ h; cases h),
      fm_none (D := PT) (e := (false, 4)) (· rfl) (by intro _ _ h; cases h),
      fm_pos (D := PT) (e := (true, 3)) (by decide), fm_pos (D := PT) (e := (true, 4)) (by decide)]
    rfl
  have := FP.par petersonOk PF
    (fun a b ha hb => ⟨fun h => hb (h.1.symm.trans ha), fun h => hb (h.1.trans ha)⟩)
    petersonOkΛ pF pT hF hT (by l4) (by l4) (by l4) (by l4) (by l4) (by l4)
  convert this using 2 <;> l4

theorem petersonOk_exec : (xAt 0, xAt 2) ∈ Exec petersonOk :=
  ⟨finite_l4 _, petersonOkΛ, petersonOk_lin, (xAt 0, xAt 2),
    ⟨petersonOk_fp, fun a e h => by cases a <;> simp [xAt] at h; exact h.symm,
      fun a e h => by cases a <;> simp [xAt] at h; exact h.symm⟩,
    fun _ _ h => h, by l4⟩

end Silmaril.Proofs.Semantics.SparcTso.Litmus
