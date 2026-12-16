module

public import Silmaril.SSA.SeparationComparison.History.Defs
import Silmaril.Proofs.SSA.SeparationComparison.History.Atomic
import Silmaril.Proofs.SSA.SeparationComparison.History.Pair
import Silmaril.Proofs.SSA.SeparationComparison.History.Paths
import Silmaril.Proofs.SSA.SeparationComparison.History.Programs

/-! Atomic invariant restoration on two cells of Neel Krishnaswami's
release/acquire machine. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.SeparationComparison.History
open Nom SepAlg Machine RA
open scoped Pointwise

variable {A V : Type} [DecidableEq A] [Infinite A] [Nominal A V]
  {D : Finset A} {τ x : A} {U : View A} {h : WStore A V} {P : V → Prop}

/-- Read a permitted value while preserving the shared history invariant. -/
theorem read_safe (hu : h.1.val τ = some (.view U))
    (sa : supp (⟨RKind.read, (τ, x)⟩ : (raSig A V).Act) ⊆ D) :
    (raW A V).Safe (Shared x P) D (Tree.op ⟨RKind.read, (τ, x)⟩) h
      (fun _ => Post τ U fun v _ => P v) :=
  Proofs.read_safe hu sa

/-- Publish a permitted value strictly ahead of the private view. -/
theorem write_safe {v : V} (hv : P v) (hu : h.1.val τ = some (.view U))
    (sa : supp (⟨RKind.write, (τ, x, v)⟩ : (raSig A V).Act) ⊆ D) :
    (raW A V).Safe (Shared x P) D (Tree.op ⟨RKind.write, (τ, x, v)⟩) h
      (fun _ => Post τ U fun _ K => U.ts x < K.ts x) :=
  Proofs.write_safe hv hu sa

/-- Success advances the private timestamp. Failure witnesses a permitted mismatch. -/
theorem cas_safe {test v : V} (hv : P v) (hu : h.1.val τ = some (.view U))
    (sa : supp (⟨RKind.cas, (τ, x, test, v)⟩ : (raSig A V).Act) ⊆ D) :
    (raW A V).Safe (Shared x P) D (Tree.op ⟨RKind.cas, (τ, x, test, v)⟩) h
      (fun _ => Post τ U fun b K => (b = true ∧ P test ∧ U.ts x < K.ts x) ∨
        (b = false ∧ ∃ u, P u ∧ u ≠ test)) :=
  Proofs.cas_safe hv hu sa

variable {ρ : A} {T : View A} {k z : WStore A V}

/-- A writer and a reader preserve the same shared invariant in any order. -/
theorem pair_safe {v : V} (hv : P v)
    (hu : h.1.val τ = some (.view U)) (ht : k.1.val ρ = some (.view T)) (j : Join h k z)
    (sw : supp (⟨RKind.write, (τ, x, v)⟩ : (raSig A V).Act) ⊆ D)
    (sr : supp (⟨RKind.read, (ρ, x)⟩ : (raSig A V).Act) ⊆ D) :
    (raW A V).Safe (Shared x P) D (pair τ ρ x v) z (fun _ =>
      parPost A (Post τ U fun _ K => U.ts x < K.ts x) (Post ρ T fun b _ => P b)) :=
  Proofs.pair_safe hv hu ht j sw sr

/-- Starting from the zero views, every exit reads either the old or the new value. -/
theorem pair_bound (hn : τ ≠ ρ) (ht : τ ≠ x) (hr : ρ ≠ x) (m n : ℕ)
    {g w : WStore A (Val A)} (frame : Join (initial τ ρ x m) g w) :
    let M := raW A (Val A)
    let c := pair τ ρ x (.num n : Val A)
    ¬ M.Faults c w ∧ ∀ B u v w', M.Exits c w B (u, v) w' → v = .num m ∨ v = .num n :=
  Proofs.pair_bound hn ht hr m n frame

/-- From one common successor of the writer, the reader can still choose either message. -/
theorem after_write (hn : τ ≠ ρ) (ht : τ ≠ x) (hr : ρ ≠ x) (m n : ℕ)
    {g w : WStore A (Val A)} (frame : Join (initial τ ρ x m) g w) :
    let M := raW A (Val A)
    ∃ s, M.Step (Tree.op ⟨RKind.write, (τ, x, .num n)⟩) w ∅ (Tree.ret ()) s ∧
      ∀ b : Val A, b = .num m ∨ b = .num n →
        ∃ t, M.Step (Tree.op ⟨RKind.read, (ρ, x)⟩) s ∅ (Tree.ret b) t :=
  Proofs.after_write hn ht hr m n frame

/-- With any well-formed frame both values occur in name-free scheduled exits. -/
theorem pair_values (hn : τ ≠ ρ) (ht : τ ≠ x) (hr : ρ ≠ x) (m n : ℕ)
    {g w : WStore A (Val A)} (frame : Join (initial τ ρ x m) g w) (b : Val A) :
    (∃ w', (raW A (Val A)).Exits (pair τ ρ x (.num n)) w ∅ ((), b) w') ↔
      b = .num m ∨ b = .num n :=
  Proofs.pair_values hn ht hr m n frame b

variable {X Y : Type} [Nominal A X] [Nominal A Y]
  {c : Tree (raSig A V).R X} {d : Tree (raSig A V).R Y}

/-- An arbitrary tree of permitted accesses keeps its view and restores the history at each step. -/
theorem thread_safe (acts : Acts (Access τ x P) c) (sc : Supports (↑D : Set A) c)
    (own : h ∈ Own τ U) :
    (raW A V).Safe (Shared x P) D c h (fun _ => {q | q.2 ∈ Own τ U}) :=
  Proofs.thread_safe acts sc own

/-- Both programs may write, read and compare-and-swap the same location. -/
theorem threads_safe (l : Acts (Access τ x P) c) (r : Acts (Access ρ x P) d)
    (sc : Supports (↑D : Set A) c) (sd : Supports (↑D : Set A) d)
    (hu : h ∈ Own τ U) (ht : k ∈ Own ρ T) (j : Join h k z) :
    (raW A V).Safe (Shared x P) D (raWSched.inter c d) z
      (fun _ => parPost A {q | q.2 ∈ Own τ U} {q | q.2 ∈ Own ρ T}) :=
  Proofs.threads_safe l r sc sd hu ht j

/-- A supported set of allowed values gives a framed partial triple with the invariant restored. -/
theorem threads_triple {s : Finset A} (sp : Supports (↑s : Set A) {v | P v})
    (l : Acts (Access τ x P) c) (r : Acts (Access ρ x P) d)
    (sc : Supports (↑D : Set A) c) (sd : Supports (↑D : Set A) d) (U T : View A) :
    (raW A V).Triple (raWSched.inter c d) (star (star (Own τ U) (Own ρ T)) (Shared x P))
      (starPost (parPost A {q | q.2 ∈ Own τ U} {q | q.2 ∈ Own ρ T}) (Shared x P)) :=
  Proofs.threads_triple sp l r sc sd U T

end SSA.SeparationComparison.History
