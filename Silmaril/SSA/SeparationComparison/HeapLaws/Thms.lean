module

public import Silmaril.SSA.SeparationComparison.HeapLaws.Defs
import Silmaril.Proofs.SSA.SeparationComparison.HeapLaws.Examples
import Silmaril.Proofs.SSA.SeparationComparison.HeapLaws.Allocate
import Silmaril.Proofs.SSA.SeparationComparison.HeapLaws.Read
import Silmaril.Proofs.SSA.SeparationComparison.HeapLaws.Writes

/-! The six heap equations at exact RA stores, parallel §§9.3, 9.6 of
Neel Krishnaswami's *ssa-v2*. New Silmaril results for the heap lowering.
See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.SeparationComparison.HeapLaws
open Nom Machine RA Silmaril.SSA.RARawTriples Silmaril.SSA.RAMovingFrame

variable {A : Type} [DecidableEq A] [Infinite A]
  {τ x : A} {h : WStore A (Val A)} {U : View A} {H : Hist A (Val A)}

/-- All six equations fail on a single well-formed current representation of one live cell. -/
theorem six_fail (τ x : A) (ne : τ ≠ x) (v : Val A) :
    let M := raW A (Val A)
    ∃ h : WStore A (Val A), SC h.val τ (Heap.single x v).val ∧
      M.out (lower τ (read x)) h ≠ M.out (Tree.ret v) h ∧
      M.out (lower τ (write x v)) h ≠ M.out (Tree.ret Tick.tick) h ∧
      ∀ b c : Val A,
        M.out (lower τ ((write x b).bind fun _ => write x c)) h ≠ M.out (lower τ (write x c)) h ∧
        M.out (lower τ ((write x b).bind fun _ => free x)) h ≠ M.out (lower τ (free x)) h ∧
        M.out (lower τ (allocWrite b c)) h ≠ M.out (lower τ (alloc c)) h ∧
        M.out (lower τ ((alloc b).bind free)) h ≠ M.out (Tree.ret Tick.tick) h :=
  Proofs.six_fail τ x ne v

/-- The read equation holds at an initialized cell, even with moving frames. -/
theorem read_initial (D : Finset A) (p : Heap A) (reader : τ ∈ D) (loc : x ∉ D)
    {v : Val A} (cell : p.val x = some v) :
    let h : WStore A (Val A) := ⟨initial D p, initial_wf D p⟩
    (raW A (Val A)).Agree (lower τ (read x)) (Tree.ret v) {h} ∧
      (raW A (Val A)).AgreeAlong (lower τ (read x)) (Tree.ret v) h :=
  Proofs.read_initial D p reader loc cell

/-- Allocating then writing publishes a positive timestamp at the returned fresh key. -/
theorem alloc_write (key : h.val.val τ = some (.view U)) (b v : Val A) :
    ¬ (raW A (Val A)).RefAt (lower τ (allocWrite b v)) (lower τ (alloc v)) h :=
  Proofs.alloc_write key b v

/-- Retiring a new location leaves a history even if the name is hidden. -/
theorem alloc_free (key : h.val.val τ = some (.view U)) (v : Val A) :
    ¬ (raW A (Val A)).RefAt (lower τ ((alloc v).bind free)) (Tree.ret Tick.tick) h :=
  Proofs.alloc_free key v

/-- Framed equality with return tests every readable message and its entire view. -/
theorem read_iff (key : h.val.val τ = some (.view U)) (hist : h.val.val x = some (.hist H))
    (v : Val A) :
    (raW A (Val A)).Agree (lower τ (read x)) (Tree.ret v) {h} ↔ ExactRead x v U H :=
  Proofs.read_iff key hist v

/-- The same criterion is complete for unrestricted moving frames. -/
theorem read_along_iff (key : h.val.val τ = some (.view U)) (hist : h.val.val x = some (.hist H))
    (v : Val A) :
    (raW A (Val A)).AgreeAlong (lower τ (read x)) (Tree.ret v) h ↔ ExactRead x v U H :=
  Proofs.read_along_iff key hist v

/-- Named agreement has the same criterion for any finite bound. -/
theorem read_nom_iff (key : h.val.val τ = some (.view U)) (hist : h.val.val x = some (.hist H))
    (n : Finset A) (v : Val A) :
    (raW A (Val A)).AgreeNom n (lower τ (read x)) (Tree.ret v) h ↔ ExactRead x v U H :=
  Proofs.read_nom_iff key hist n v

/-- At the latest message, domination of its published view is necessary and sufficient. -/
theorem read_current_iff (key : h.val.val τ = some (.view U)) (hist : h.val.val x = some (.hist H))
    (last : H.Last (U.ts x)) {v : Val A} {P : View A} (msg : H.msg (U.ts x) = some (v, P)) :
    (raW A (Val A)).Agree (lower τ (read x)) (Tree.ret v) {h} ↔ ∀ y, P.ts y ≤ U.ts y :=
  Proofs.read_current_iff key hist last msg

/-- Even an exact heap representation can acquire information about an unowned location. -/
theorem read_changes_current (τ x : A) (ne : τ ≠ x) (v : Val A) :
    ∃ h : WStore A (Val A), SC h.val τ (Heap.single x v).val ∧
      ¬ (raW A (Val A)).RefAt (lower τ (read x)) (Tree.ret v) h :=
  Proofs.read_changes_current τ x ne v

/-- Even storing the same value cannot refine doing nothing. -/
theorem write_same (key : h.val.val τ = some (.view U)) (hist : h.val.val x = some (.hist H))
    (v : Val A) :
    ¬ (raW A (Val A)).RefAt (lower τ (write x v)) (Tree.ret Tick.tick) h :=
  Proofs.write_same key hist v

/-- On a current history deleting the first of two writes fails exact refinement. -/
theorem write_write (cur : AtLast h.val τ x) (b v : Val A) :
    ¬ (raW A (Val A)).RefAt (lower τ (write x v))
      (lower τ ((write x b).bind fun _ => write x v)) h :=
  Proofs.write_write cur b v

/-- Logical free also publishes a message. A prior write cannot be erased. -/
theorem write_free (cur : AtLast h.val τ x) (b : Val A) :
    ¬ (raW A (Val A)).RefAt (lower τ (free x))
      (lower τ ((write x b).bind fun _ => free x)) h :=
  Proofs.write_free cur b

end SSA.SeparationComparison.HeapLaws
