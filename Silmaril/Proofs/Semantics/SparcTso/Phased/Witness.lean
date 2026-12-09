module

public import Silmaril.Semantics.SparcTso.LiteralWitness.Defs
public import Silmaril.Semantics.SparcTso.Phased.Thms
public import Silmaril.Semantics.SparcTso.Execution.Thms
public import Silmaril.Semantics.SparcTso.Footprint.Thms

/-!
# SPARC TSO: a literal-reading phased execution violating the termination axiom

One location `()` with values in `ℕ`.

* `α`: from `σ₀ = [x:0, x̄:0₀]`, read `x = 0` forever; each phase is an execution
  `(σ₀, σ₀)` of `{x = 0}`.
* `β`: from `σ₀`, the execution `(σ₀, σ₁)` of `x̄ := 1 → x := 1`, then read `x = 1`
  forever from `σ₁ = [x:1, x̄:0₀]`.

Both are chains of non-empty executable phases with matching endpoints. The `ω·2`
pomset `α · β` is in the literal `P_E(σ₀)`, and its `π₂` violates the termination
axiom: the write `x := 1` of `β₀` is above every read of `α`.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Phased.Witness

open Silmaril.Semantics.SparcTso.LiteralWitness

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.SparcTso.Phased
open Silmaril.Semantics.Pomset BState Footstep

theorem st_eq (v : ℕ) : st v = union (gl () v) (bf () (BEntry.mk v 0)) := by
  funext l; cases l <;> rfl

theorem st_finite (v : ℕ) : (st v).Finite := by
  refine Set.Finite.subset (Set.toFinite ({.glob (), .buf ()} : Set (Locs Unit))) ?_
  rintro (⟨⟩ | ⟨⟩) _ <;> simp

theorem st_zeta (v : ℕ) : Zeta (st v) := by
  intro x e he
  cases x
  exact (Option.some.inj he).symm

theorem upd_empty (σ : BState Unit ℕ) : upd σ BState.empty = σ := by
  funext l; rw [BState.upd_apply]; rfl

theorem upd_self (σ : BState Unit ℕ) : upd σ σ = σ := by
  funext l; rw [BState.upd_apply]; cases σ l <;> rfl

theorem zeta_empty : Zeta (BState.empty : BState Unit ℕ) := fun _ _ h => by cases h

theorem sub_refl (σ : BState Unit ℕ) : BState.Sub σ σ := fun _ _ h => h

theorem exec_read (v : ℕ) : (st v, st v) ∈ Exec (readP v) := by
  have h := Exec.of_chain (P := readP v) [(PUnit.unit, [])] (List.cons_ne_nil _ _)
    (List.pairwise_singleton _ _) (fun _ => List.mem_singleton_self _) (by simp)
    (s := (st v, BState.empty)) ?_ (st_zeta v) zeta_empty (st_finite v) (sub_refl _)
  · rwa [upd_empty] at h
  · show (st v, BState.empty) ∈ chainFp [(Act.read () v, [])]
    simp only [chainFp, envFp, seqFp_unitFp]
    exact Or.inl (by rw [st_eq])

/-- Footstep of `x̄ := 1` from an empty buffer. -/
def s₁ : Footstep Unit ℕ := (bf () .zero, bf () (.succ 1 0))

/-- Footstep of the flush `x := 1`. -/
def s₂ : Footstep Unit ℕ := (union (gl () 0) (bf () (.succ 1 0)), union (gl () 1) (bf () .zero))

theorem s₁_mem : s₁ ∈ (Act.bufWrite () 1 : Act Unit ℕ).footprint := ⟨1, 0, rfl⟩

theorem s₂_mem : s₂ ∈ (Act.write () 1 : Act Unit ℕ).footprint := ⟨0, 1, 0, rfl⟩

theorem seqOk_s : SeqOk s₁ s₂ := by
  intro l a b ha hb
  cases l <;> simp_all [s₁, s₂, BState.upd, BState.union, BState.sdiff, bf, gl]

theorem seq_s : s₁.seq s₂ = (st 0, st 1) := by
  refine Prod.ext ?_ ?_ <;> funext l <;> cases l <;> rfl

theorem exec_write : (st 0, st 1) ∈ Exec writeP := by
  have h := Exec.of_chain (P := writeP) [((0 : Fin 2), []), ((1 : Fin 2), [])] (List.cons_ne_nil _ _)
    (show List.Pairwise (fun a b : Fin 2 => a < b) [0, 1] by decide)
    (fun e => by revert e; show ∀ e : Fin 2, e ∈ [(0 : Fin 2), 1]; decide) (by simp)
    (s := (st 0, st 1)) ?_ (st_zeta 0) (st_zeta 1) (st_finite 0) (sub_refl _)
  · rwa [show upd (st 0) (st 1) = st 1 by funext l; cases l <;> rfl] at h
  · show (st 0, st 1) ∈ chainFp [(Act.bufWrite () 1, []), (Act.write () 1, [])]
    simp only [chainFp, envFp, seqFp_unitFp]
    exact ⟨s₁, s₁_mem, s₂, s₂_mem, seqOk_s, seq_s.symm⟩

/-! ## The two chains -/

theorem valid_read (v : ℕ) : ValidPhase Exec (st v, readP v, st v) :=
  ⟨Exec.finite_events (exec_read v), exec_read v⟩

theorem chain_α : Chain Exec BState.upd (st 0) α :=
  ⟨rfl, fun _ => ⟨valid_read 0, (upd_self _).symm⟩⟩

theorem chain_β : Chain Exec BState.upd (st 0) β := by
  refine ⟨rfl, fun i => ?_⟩
  cases i with
  | zero => exact ⟨⟨Exec.finite_events exec_write, exec_write⟩,
      (show upd (st 0) (st 1) = st 1 by funext l; cases l <;> rfl).symm⟩
  | succ i => exact ⟨valid_read 1, (upd_self _).symm⟩

/-- `α · β` is in the literal `P_E(σ₀)`. -/
theorem literal : TsoPhasedFrom (st 0) (omegaTwo α β) :=
  phasedFrom_omegaTwo Exec BState.upd chain_α β

/-- … and `π₂(α · β)` violates the termination axiom. -/
theorem not_termination : ¬ TerminationAxiom (proj (omegaTwo α β)) := by
  intro h
  obtain ⟨j, hj⟩ := h ⟨.inr ⟨0⟩, (1 : Fin 2)⟩ () 1 rfl
    (fun j => ⟨.inl ⟨j⟩, PUnit.unit⟩) (fun _ => ⟨0, rfl⟩) (fun j => Or.inl (Nat.lt_succ_self j))
  rcases hj with h | ⟨h, _⟩
  · exact h
  · exact Sum.inr_ne_inl h

end Silmaril.Proofs.Semantics.SparcTso.Phased.Witness
