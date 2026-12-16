module

public import Silmaril.SSA.KrishnaswamiDec16.RA.View.Thms
public import Silmaril.SSA.Krishnaswami.Model.Heap.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Hist.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# Histories (notes/concurrent/ra/model.md R1)

An entry of a location is a timestamp `t ≥ 1`, a value and a view.  A history is a finite set of
entries with distinct timestamps, and it is not empty.

* `RAV.Hist 𝔸`: a history.  It is a history of `Model/RAState.lean` (a partial function from
  timestamps to messages, with a finite domain, so the timestamps are distinct), that has a message
  and has none at the timestamp `0`.  The values are those of the standard model.
* `Hist.msg h t`: the value and the view of the entry at the timestamp `t`.
* `Hist.lastTs`, `Hist.last`, `Hist.lastVal`, `Hist.lastVw`: the timestamp, the message, the value
  and the view of the last entry.  `Hist.firstTs`: the timestamp of the first entry.
* `Hist.one t ht e`: the history with the one entry `e` at `t`.
* The histories are a nominal set: a permutation acts on the values and the views, and not on the
  timestamps.  `lastTs_smul`, `firstTs_smul`, `last_smul`, `smul_one`.
* `Hist.supp_last_subset`, `Hist.supp_one`: names.
-/

@[expose] public section

namespace SSA

open Nom

namespace RAV

/-- A history: finitely many entries, at distinct timestamps that are at least `1`, and at least
one entry. -/
structure Hist (𝔸 : Type) where
  /-- the entries, as a history of `Model/RAState.lean` -/
  toHist : RA.Hist 𝔸 (Val 𝔸)
  /-- a history is not empty -/
  ne : ∃ t, toHist.msg t ≠ none
  /-- no entry at the timestamp `0` -/
  pos : toHist.msg 0 = none

namespace Hist

variable {𝔸 : Type}

/-- The value and the view of the entry at the timestamp `t`. -/
def msg (h : Hist 𝔸) (t : ℕ) : Option (Val 𝔸 × RA.View 𝔸) := h.toHist.msg t

theorem exists_last (h : Hist 𝔸) : ∃ T, h.toHist.Last T := by
  obtain ⟨t, ht⟩ := h.ne
  obtain ⟨T, -, hT⟩ := h.toHist.exists_last ht
  exact ⟨T, hT⟩

/-- The timestamp of the last entry. -/
noncomputable def lastTs (h : Hist 𝔸) : ℕ := Classical.choose h.exists_last

theorem msg_lastTs_ne (h : Hist 𝔸) : h.msg h.lastTs ≠ none :=
  (Classical.choose_spec h.exists_last).1

/-- The timestamp of the first entry. -/
noncomputable def firstTs (h : Hist 𝔸) : ℕ := @Nat.find _ (Classical.decPred _) h.ne

/-- The value and the view of the last entry. -/
noncomputable def last (h : Hist 𝔸) : Val 𝔸 × RA.View 𝔸 :=
  (h.msg h.lastTs).get (Option.isSome_iff_ne_none.2 h.msg_lastTs_ne)

/-- The value of the last entry. -/
noncomputable def lastVal (h : Hist 𝔸) : Val 𝔸 := h.last.1

/-- The view of the last entry. -/
noncomputable def lastVw (h : Hist 𝔸) : RA.View 𝔸 := h.last.2

/-! ## The history with one entry -/

/-- The history with the one entry `e` at the timestamp `t`. -/
def one (t : ℕ) (ht : 0 < t) (e : Val 𝔸 × RA.View 𝔸) : Hist 𝔸 where
  toHist := RA.Hist.empty.add t e
  ne := ⟨t, by rw [RA.Hist.add_msg_self]; exact Option.some_ne_none e⟩
  pos := RA.Hist.add_msg_ne _ e (Nat.ne_of_lt ht)

/-! ## The action of the permutations -/

theorem smul_ne_none {π : FinPerm 𝔸} {x : Option (Val 𝔸 × RA.View 𝔸)} :
    π • x ≠ none ↔ x ≠ none := by
  cases x with
  | none => exact Iff.rfl
  | some e => exact ⟨fun _ => Option.some_ne_none e, fun _ => Option.some_ne_none (π • e)⟩

instance : SMul (FinPerm 𝔸) (Hist 𝔸) where
  smul π h := ⟨π • h.toHist, by
    obtain ⟨t, ht⟩ := h.ne
    exact ⟨t, smul_ne_none.2 ht⟩, by
    show π • h.toHist.msg 0 = none
    rw [h.pos]
    rfl⟩

end Hist

end RAV

end SSA
