module

public import Silmaril.SSA.SeparationComparison.HeapLaws.Defs
import Silmaril.Proofs.SSA.SeparationComparison.HeapLaws.Read
import Silmaril.Proofs.SSA.SeparationComparison.HeapLaws.Writes
import Silmaril.Proofs.SSA.SeparationComparison.HeapLaws.Allocate

/-! Silmaril proofs for Neel Krishnaswami's *ssa-v2*, parallel §§9.3, 9.6.
See `NOTICES/KrishnaswamiSSA` for the source attribution and revision. -/

public section
namespace SSA.SeparationComparison.HeapLaws.Proofs
open Nom Machine RA Silmaril.SSA.RARawTriples Silmaril.SSA.RAMovingFrame

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {τ x : A} {h : WStore A (Val A)} {U : View A} {H : Hist A (Val A)}

theorem six_fail (τ x : A) (ne : τ ≠ x) (v : Val A) :
    let M := raW A (Val A)
    ∃ h : WStore A (Val A), SC h.val τ (Heap.single x v).val ∧
      M.out (lower τ (read x)) h ≠ M.out (Tree.ret v) h ∧
      M.out (lower τ (write x v)) h ≠ M.out (Tree.ret Tick.tick) h ∧
      ∀ b c : Val A,
        M.out (lower τ ((write x b).bind fun _ => write x c)) h ≠ M.out (lower τ (write x c)) h ∧
        M.out (lower τ ((write x b).bind fun _ => free x)) h ≠ M.out (lower τ (free x)) h ∧
        M.out (lower τ (allocWrite b c)) h ≠ M.out (lower τ (alloc c)) h ∧
        M.out (lower τ ((alloc b).bind free)) h ≠ M.out (Tree.ret Tick.tick) h := by
  obtain ⟨h, sc, no⟩ := read_changes_current τ x ne v
  obtain ⟨U, key, _, cells⟩ := id sc
  rcases cells x ne.symm with ⟨absent, _⟩ | ⟨_, H, _, _, hist, last, _⟩
  · simp [Heap.single_val] at absent
  have cur : AtLast h.val τ x := ⟨U, H, key, hist, last⟩
  refine ⟨h, sc, fun e => no (out_eq_iff_refAt.mp e).1,
    fun e => write_same key hist v (out_eq_iff_refAt.mp e).1, fun b c => ?_⟩
  exact ⟨fun e => write_write cur b c (out_eq_iff_refAt.mp e).2,
    fun e => write_free cur b (out_eq_iff_refAt.mp e).2,
    fun e => alloc_write key b c (out_eq_iff_refAt.mp e).1,
    fun e => alloc_free key b (out_eq_iff_refAt.mp e).1⟩

theorem read_initial (D : Finset A) (p : Heap A) (reader : τ ∈ D) (loc : x ∉ D)
    {v : Val A} (cell : p.val x = some v) :
    let h : WStore A (Val A) := ⟨initial D p, initial_wf D p⟩
    (raW A (Val A)).Agree (lower τ (read x)) (Tree.ret v) {h} ∧
      (raW A (Val A)).AgreeAlong (lower τ (read x)) (Tree.ret v) h := by
  let h : WStore A (Val A) := ⟨initial D p, initial_wf D p⟩
  have key : h.val.val τ = some (.view View.zero) := by simp [h, initial, reader]
  have hist : h.val.val x = some (.hist (Hist.empty.add 0 (v, View.zero))) := by
    simp [h, initial, loc, cell]
  have good : ExactRead x v View.zero (Hist.empty.add 0 (v, View.zero)) := by
    intro t b P _ e
    by_cases ht : t = 0
    · subst t
      cases Option.some.inj e
      exact ⟨rfl, fun _ => le_rfl⟩
    simp [Hist.add_msg, ht, Hist.empty] at e
  exact ⟨(read_iff key hist v).mpr good, (read_along_iff key hist v).mpr good⟩

end SSA.SeparationComparison.HeapLaws.Proofs
