module

public import Silmaril.SSA.SeparationComparison.History.Defs
import Silmaril.Proofs.SSA.SeparationComparison.History.Atomic

/-! Interleave two threads around one unlocked history of Neel Krishnaswami's
`raW`. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.SeparationComparison.History.Proofs
open Nom SepAlg Machine RA

variable {A V : Type} [DecidableEq A] [Infinite A] [Nominal A V]
  {D : Finset A} {τ ρ x : A} {U T : View A} {h k z : WStore A V} {P : V → Prop}

theorem pair_safe {v : V} (hv : P v)
    (hu : h.1.val τ = some (.view U)) (ht : k.1.val ρ = some (.view T)) (j : Join h k z)
    (sw : supp (⟨RKind.write, (τ, x, v)⟩ : (raSig A V).Act) ⊆ D)
    (sr : supp (⟨RKind.read, (ρ, x)⟩ : (raSig A V).Act) ⊆ D) :
    (raW A V).Safe (Shared x P) D (pair τ ρ x v) z (fun _ =>
      parPost A (Post τ U fun _ K => U.ts x < K.ts x) (Post ρ T fun b _ => P b)) :=
  Safe.inter raWSched monotone_const monotone_const (write_safe hv hu sw) (read_safe ht sr) j

open Silmaril.SSA.RARawTriples (initial_wf initial_join)

private noncomputable def part (D : Finset A) (h : Heap A) : WStore A (Val A) :=
  ⟨Silmaril.SSA.RARawTriples.initial D h, initial_wf D h⟩

omit [Infinite A] in
private theorem parts (hn : τ ≠ ρ) (ht : τ ≠ x) (hr : ρ ≠ x) (m n : ℕ) :
    ∃ h k z s : WStore A (Val A), h.1.val τ = some (.view .zero) ∧
      k.1.val ρ = some (.view .zero) ∧ Join h k z ∧ Join z s (initial τ ρ x m) ∧
      s ∈ Shared x (fun v => v = .num m ∨ v = .num n) := by
  let H := Heap.single x (.num m)
  refine ⟨part {τ} .empty, part {ρ} .empty, part {τ, ρ} .empty, part ∅ H,
    by simp [part, Silmaril.SSA.RARawTriples.initial],
    by simp [part, Silmaril.SSA.RARawTriples.initial], ?_, ?_, ?_⟩
  · have j := initial_join {τ} {ρ} (Heap.empty : Heap A) Heap.empty (by simp [Heap.empty, hn])
    rw [Finset.singleton_union] at j
    exact j
  · have j := initial_join {τ, ρ} ∅ (Heap.empty : Heap A) H (by simp [H, Heap.empty, ht.symm, hr.symm])
    rw [Finset.union_empty] at j
    exact j
  · refine ⟨Hist.empty.add 0 (.num m, .zero), ?_, ?_⟩
    · simp [part, Silmaril.SSA.RARawTriples.initial, H, Heap.single_val]
    · intro t v U e
      by_cases eq : t = 0
      · subst t
        rw [Hist.add_msg_self] at e
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
        exact ⟨.inl rfl, rfl⟩
      · rw [Hist.add_msg_ne _ _ eq] at e
        cases e

theorem pair_bound (hn : τ ≠ ρ) (ht : τ ≠ x) (hr : ρ ≠ x) (m n : ℕ)
    {g w : WStore A (Val A)} (frame : Join (initial τ ρ x m) g w) :
    let M := raW A (Val A)
    let c := pair τ ρ x (.num n : Val A)
    ¬ M.Faults c w ∧ ∀ B u v w', M.Exits c w B (u, v) w' → v = .num m ∨ v = .num n := by
  intro M c
  obtain ⟨h, k, z, s, hu, hv, j, f, hi⟩ := parts hn ht hr m n
  let D : Finset A := supp (⟨RKind.write, (τ, x, .num n)⟩ : (raSig A (Val A)).Act) ∪
    supp (⟨RKind.read, (ρ, x)⟩ : (raSig A (Val A)).Act)
  have safe := pair_safe (D := D) (x := x) (v := Val.num n) (P := fun v => v = .num m ∨ v = .num n)
    (Or.inr rfl) hu hv j Finset.subset_union_left Finset.subset_union_right
  refine ⟨safe.not_faults raW_equivariant hi f frame, ?_⟩
  intro B u v w' ex
  obtain ⟨_, ⟨_, b⟩, _, e, eq⟩ := ex.avoiding raW_equivariant D
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, value⟩ := Safe.exitsAv e safe hi f frame
  obtain ⟨π, pe, _⟩ := Res.mk_eq_mk.mp eq.symm
  have pv : π • b = v := congrArg (fun p => p.1.2) pe
  rcases value with rfl | rfl
  · exact .inl pv.symm
  · exact .inr pv.symm

end SSA.SeparationComparison.History.Proofs
